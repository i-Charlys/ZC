#!/usr/bin/env python3
"""Share of real ZC functions whose behaviour the exact engines can encode. Usage: corpus_exact.py DIR..."""
from __future__ import annotations

import collections
import hashlib
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import corpus  # noqa: E402
import exact  # noqa: E402
import finite_proof as fp  # noqa: E402


def main(dirs):
    seen, tally = set(), collections.Counter()
    for d in dirs:
        for path in sorted(pathlib.Path(d).resolve().rglob("*.zc")):
            if "experiments" in path.parts:
                continue
            try:
                mod = fp.Module(str(path))
            except Exception:
                continue
            lines = path.read_text(encoding="utf-8").split("\n")
            for f in corpus.functions(mod):
                key = hashlib.sha256("\n".join(lines[f.span.start_line - 1: f.span.end_line]).encode()).digest()
                if key in seen:
                    continue
                seen.add(key)
                tally["functions"] += 1
                diagram = ring = False
                if f.name in mod.tc.fns and not f.requires:
                    r = exact.bdd_compare(mod, f.name, f.name)
                    diagram = r[0] == "equal"
                    try:
                        ring = exact.ring_compare(mod, f.name, f.name)[0] == "equal"
                    except Exception:
                        ring = False
                tally["diagram"] += diagram
                tally["ring"] += ring
                tally["either"] += diagram or ring
    print(dict(tally), f"-> {100 * tally['either'] / tally['functions']:.1f}%")


if __name__ == "__main__":
    main(sys.argv[1:])
