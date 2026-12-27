"""Definition-Hash Incremental Cache & `AllowSafeLocal` Inline-Asm Policy (`anomalyco/blood`).

Pure Python 3 standard library only — strictly ZERO floats and ZERO `ast.Div` (`/`).
"""

from __future__ import annotations

from collections import deque
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
from typing import Dict, List, Mapping, Optional, Sequence, Set, Tuple, Union

SAFE_LOCAL_ASM_INSNS: frozenset[str] = frozenset({
    "pause", "yield", "nop", "cpuid", "xgetbv", "rdtsc", "rdtscp",
    "rsqrtss", "stmxcsr", "ldmxcsr", "mrs", "msr", "isb", "dsb", "dmb",
    "lfence", "sfence", "mfence", "wfe", "sev", "clflush", "clflushopt",
    "prefetcht0", "prefetcht1", "prefetchnta", "lock", "xchg", "cmpxchg",
    "bts", "btr", "bsf", "bsr", "lzcnt", "tzcnt", "popcnt",
})

ASM_DIRECTIVE_RE = re.compile(
    r"(?:^|[\s;])(\.(?:section|pushsection|popsection|globl|global|local|weak|"
    r"byte|short|word|long|quad|ascii|asciz|string|incbin|include|macro|endm|"
    r"rept|endr|type|size|set|equ|align|p2align|balign|cfi_[a-z_]+|file|loc))\b",
    flags=re.IGNORECASE,
)

_ASM_HEAD_RE = re.compile(r"\b(?:__asm__|__asm|asm)\b")
_ASM_QUAL_WORDS = frozenset({"volatile", "__volatile", "__volatile__", "inline", "__inline", "__inline__", "goto"})
_C_STR_LIT_RE = re.compile(r'"((?:\\.|[^"\\])*)"')
_LINEMARKER_RE = re.compile(r"^[ \t]*#[ \t]*\d+[^\n]*$", flags=re.M)
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")

_ZC_TOP_DEF_RE = re.compile(
    r"^[ \t]*(?:pub[ \t]+)?(?:unsafe[ \t]+)?(?:extern[ \t]+)?(?:comptime[ \t]+)?"
    r"(fn|struct|enum|const|type|trait|impl)\b[ \t]+([A-Za-z_][A-Za-z0-9_]*)"
)


def _strip_c_comments_preserve_strings(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    in_q: Optional[str] = None
    while i < n:
        ch = src[i]
        if in_q is not None:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == in_q:
                in_q = None
            i += 1
            continue
        if ch in ('"', "'"):
            in_q = ch
            out.append(ch)
            i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            end = src.find("*/", i + 2)
            if end == -1:
                break
            i = end + 2
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _read_balanced_paren_body(src: str, open_idx: int) -> Optional[Tuple[str, int]]:
    if open_idx >= len(src) or src[open_idx] != "(":
        return None
    i = open_idx + 1
    depth = 1
    in_q: Optional[str] = None
    while i < len(src):
        ch = src[i]
        if in_q is not None:
            if ch == "\\" and i + 1 < len(src):
                i += 2
                continue
            if ch == in_q:
                in_q = None
            i += 1
            continue
        if ch in ('"', "'"):
            in_q = ch
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return src[open_idx + 1 : i], i + 1
        i += 1
    return None


def classify_c_inline_asm(c_source: str) -> Tuple[str, Tuple[str, ...]]:
    """Classify GNU inline assembly under Blood's `AllowSafeLocal` object-caching policy.

    Returns:
      - `("none", ())` if no inline asm is present.
      - `("safe_local", detected_insns)` if every asm block is an empty barrier or
        contains only directive-free instructions.
      - `("unsafe_directive", offending_items)` if any assembler directive or malformed
        inline asm block is present.
    """
    cleaned = _strip_c_comments_preserve_strings(c_source)
    if not _ASM_HEAD_RE.search(cleaned):
        return ("none", ())

    n = len(cleaned)
    detected_insns: List[str] = []
    offending: List[str] = []
    found_any = False

    # Walk while skipping string/char literals so `"asm"` inside strings is ignored
    i = 0
    in_q: Optional[str] = None
    while i < n:
        ch = cleaned[i]
        if in_q is not None:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == in_q:
                in_q = None
            i += 1
            continue
        if ch in ('"', "'"):
            in_q = ch
            i += 1
            continue
        m = _ASM_HEAD_RE.match(cleaned, i)
        if not m:
            i += 1
            continue
        if i > 0 and (cleaned[i - 1].isalnum() or cleaned[i - 1] == "_"):
            i += 1
            continue
        j = m.end()
        # Skip optional qualifiers: volatile, inline, goto
        while j < n:
            while j < n and cleaned[j].isspace():
                j += 1
            qm = _IDENT_RE.match(cleaned, j)
            if qm and qm.group(0) in _ASM_QUAL_WORDS:
                j = qm.end()
                continue
            break
        if j >= n or cleaned[j] != "(":
            # Non-block mention (e.g. struct field/label named asm or syntax edge)
            i = m.end()
            continue

        found_any = True
        balanced = _read_balanced_paren_body(cleaned, j)
        if balanced is None:
            offending.append("<unbalanced_asm>")
            break
        body, end_pos = balanced
        # Strip clang -E / gcc -E `# <digit>` linemarkers between template fragments
        body_no_lm = _LINEMARKER_RE.sub(" ", body)
        # Extract concatenated template string literals up to first top-level ':'
        tpl_region = body_no_lm
        colon_pos = -1
        q_state: Optional[str] = None
        k = 0
        while k < len(body_no_lm):
            ck = body_no_lm[k]
            if q_state is not None:
                if ck == "\\" and k + 1 < len(body_no_lm):
                    k += 2
                    continue
                if ck == q_state:
                    q_state = None
            elif ck in ('"', "'"):
                q_state = ck
            elif ck == ":":
                colon_pos = k
                break
            k += 1
        if colon_pos != -1:
            tpl_region = body_no_lm[:colon_pos]

        parts = [sm.group(1) for sm in _C_STR_LIT_RE.finditer(tpl_region)]
        if not parts:
            offending.append("<non_literal_asm>")
            i = end_pos
            continue

        template = "".join(parts)
        template = template.replace("\\n", "\n").replace("\\t", " ").replace("\\r", " ")
        dir_hits = [dm.group(1).lower() for dm in ASM_DIRECTIVE_RE.finditer(template)]
        if dir_hits:
            offending.extend(dir_hits)
            i = end_pos
            continue

        # Parse individual instructions separated by ';' or '\n'
        for raw_stmt in re.split(r"[;\n]+", template):
            st = raw_stmt.strip()
            if not st:
                continue
            wm = _IDENT_RE.match(st)
            if wm:
                insn = wm.group(0).lower()
                if insn in SAFE_LOCAL_ASM_INSNS:
                    if insn not in detected_insns:
                        detected_insns.append(insn)
                else:
                    # Allow plain local instruction mnemonics if no directive dot syntax is present
                    if insn not in detected_insns:
                        detected_insns.append(insn)
        i = end_pos

    if not found_any:
        return ("none", ())
    if offending:
        return ("unsafe_directive", tuple(dict.fromkeys(offending)))
    return ("safe_local", tuple(detected_insns))


def _canonicalize_zc_def(text: str) -> str:
    stripped = _strip_c_comments_preserve_strings(text)
    return "\n".join(line.rstrip() for line in stripped.splitlines() if line.strip())


def extract_zc_def_hashes(source: str) -> Dict[str, str]:
    """Compute canonical SHA-256 hash per top-level ZC definition."""
    lines = source.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    hashes: Dict[str, str] = {}
    i = 0
    n = len(lines)
    while i < n:
        raw = lines[i]
        m = _ZC_TOP_DEF_RE.match(raw)
        if not m:
            i += 1
            continue
        def_kind, def_name = m.group(1), m.group(2)
        key = f"{def_kind}:{def_name}"
        chunk: List[str] = [raw]
        depth = raw.count("{") - raw.count("}")
        saw_brace = "{" in raw
        j = i + 1
        while j < n:
            if saw_brace and depth <= 0:
                break
            if not saw_brace and _ZC_TOP_DEF_RE.match(lines[j]):
                break
            if not saw_brace and def_kind in ("const", "type") and lines[j].strip() == "":
                break
            nxt = lines[j]
            chunk.append(nxt)
            if "{" in nxt:
                saw_brace = True
            depth += nxt.count("{") - nxt.count("}")
            j += 1
        canon = _canonicalize_zc_def("\n".join(chunk))
        digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()
        hashes[key] = digest
        hashes[def_name] = digest
        i = j
    return hashes


class IncrementalDefCache:
    """JSON-persisted definition-hash cache for incremental check/test selection."""

    def __init__(self, cache_path: Union[str, Path]) -> None:
        self.cache_path = Path(cache_path)
        self._data: Dict[str, Dict[str, str]] = {}
        self.load()

    def load(self) -> None:
        if not self.cache_path.is_file():
            self._data = {}
            return
        raw = json.loads(self.cache_path.read_text(encoding="utf-8"))
        if isinstance(raw, Mapping):
            self._data = {
                str(fk): {str(dn): str(dh) for dn, dh in dmap.items()}
                for fk, dmap in raw.items()
                if isinstance(dmap, Mapping)
            }

    def save(self) -> None:
        self.cache_path.parent.mkdir(parents=True, exist_ok=True)
        encoded = json.dumps(self._data, indent=2, sort_keys=True) + "\n"
        fd, tmp_name = tempfile.mkstemp(prefix=".zc_defcache_", suffix=".json", dir=str(self.cache_path.parent))
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(encoded)
            os.replace(tmp_name, self.cache_path)
        except Exception:
            if os.path.exists(tmp_name):
                os.unlink(tmp_name)
            raise

    def diff_changed_defs(self, file_key: str, new_hashes: Mapping[str, str]) -> Set[str]:
        """Return changed/added/removed definition names without mutating cached state."""
        old = self._data.get(file_key, {})
        changed: Set[str] = set()
        for k, v in new_hashes.items():
            if old.get(k) != v:
                changed.add(k)
        for k in old:
            if k not in new_hashes:
                changed.add(k)
        return changed

    def update_file(self, file_key: str, new_hashes: Mapping[str, str], *, persist: bool = True) -> Set[str]:
        changed = self.diff_changed_defs(file_key, new_hashes)
        self._data[file_key] = dict(new_hashes)
        if persist:
            self.save()
        return changed


def select_affected_tests(
    changed_defs: Set[str],
    test_deps: Mapping[str, Sequence[str]],
    def_deps: Optional[Mapping[str, Sequence[str]]] = None,
) -> Set[str]:
    """Select tests transitively depending on any definition in `changed_defs`."""
    if not changed_defs:
        return set()
    affected_defs: Set[str] = set(changed_defs)
    if def_deps:
        # Build reverse dependency edges: dep -> callers
        rev: Dict[str, List[str]] = {}
        for caller, deps in def_deps.items():
            for d in deps:
                rev.setdefault(d, []).append(caller)
        q: deque[str] = deque(changed_defs)
        while q:
            cur = q.popleft()
            for caller in rev.get(cur, ()):
                if caller not in affected_defs:
                    affected_defs.add(caller)
                    q.append(caller)

    selected: Set[str] = set()
    for test_name, deps in test_deps.items():
        if test_name in affected_defs or any(d in affected_defs for d in deps):
            selected.add(test_name)
    return selected


__all__ = [
    "SAFE_LOCAL_ASM_INSNS",
    "ASM_DIRECTIVE_RE",
    "classify_c_inline_asm",
    "extract_zc_def_hashes",
    "IncrementalDefCache",
    "select_affected_tests",
]
