#!/usr/bin/env python3
"""Share of real ZC functions in each class. Usage: corpus.py DIR [DIR...]"""
from __future__ import annotations

import collections
import hashlib
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import finite_proof as fp  # noqa: E402
from zclang import ast as A  # noqa: E402


def functions(mod):
    for item in mod.prog.items:
        fns = item.methods if isinstance(item, A.ImplBlock) else (item,)
        for f in fns:
            if isinstance(f, A.FnDef) and pathlib.Path(f.span.file).resolve() == pathlib.Path(mod.path).resolve():
                yield f


def main(dirs):
    seen, classes, why, members = set(), collections.Counter(), collections.Counter(), []
    failed, contracts, total_files = [], 0, 0
    for d in dirs:
        for path in sorted(pathlib.Path(d).resolve().rglob("*.zc")):
            if "experiments" in path.parts:
                continue
            total_files += 1
            src = path.read_text(encoding="utf-8", errors="replace")
            try:
                mod = fp.Module(str(path))
            except Exception as exc:
                failed.append((path, str(exc)[:90]))
                continue
            lines = src.split("\n")
            for f in functions(mod):
                text = "\n".join(lines[f.span.start_line - 1: f.span.end_line])
                key = hashlib.sha256(text.encode()).hexdigest()
                if key in seen:
                    continue
                seen.add(key)
                contracts += bool(f.requires or f.ensures) or bool(re.search(r"\b(invariant|decreases)\s*\(", text))
                s, reasons = fp.summarize(mod, f.name) if f.name in mod.tc.fns else (None, {"affine": "generic"})
                if s:
                    classes[s.domain] += 1
                    members.append((s.domain, f.name, path.name, s.n_bits, s.degree))
                else:
                    classes["neither"] += 1
                    why[re.sub(r"`[^`]*`|0x\w+|\d+", "_", reasons.get("affine", "?"))] += 1
    n = sum(classes.values())
    print(f"files {total_files}, not loadable alone {len(failed)}; distinct functions {n}")
    for k in ("affine", "poly", "neither"):
        print(f"  {k:8} {classes[k]:4}  {100 * classes[k] / n:.1f}%")
    print(f"functions with any contract: {contracts} ({100 * contracts / n:.1f}%)")
    print("members:")
    for m in sorted(members):
        print("  ", *m)
    print("why not affine (top):")
    for k, v in why.most_common(14):
        print(f"  {v:4}  {k}")
    for p, e in failed:
        print("  unloaded:", p.name, e)


if __name__ == "__main__":
    main(sys.argv[1:])
