#!/usr/bin/env python3
"""What is left of "I don't know"? Shrink an unproved contract to a region.

For every function of the repository whose ``ensures`` is RUNTIME_CHECKED, the
input space is cut into boxes. A box is added as extra ``requires`` clauses and the
compiler's own verifier is run again: if everything is then proved, the box needs
no run-time check. What stays unproved is the residue, an over-approximation by
construction (it only relies on the existing prover).
"""
from __future__ import annotations

import collections
import pathlib
import re
import sys
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import contracts_corpus as cc  # noqa: E402

BUDGET = 96  # verifier runs per function


def unproved_functions():
    seen = set()
    for origin, source in cc.programs():
        if "ensures" not in source:
            continue
        status, _ = cc.check(source)
        if status is None:
            continue
        prog = cc.driver.parse_source(source, filename="m.zc")
        for f in prog.items:
            if type(f).__name__ != "FnDef" or not f.ensures:
                continue
            key = re.sub(r"\s+", "", source[f.span.start_offset: f.span.end_offset])
            if key in seen:
                continue
            seen.add(key)
            if any(s != "PROVED_FARKAS" for _, s in status.get(f.name, [])):
                yield origin, source, f


def split(lo, hi):
    """Cut at zero, then halfway in number of bits."""
    if lo < 0 <= hi:
        return (lo, -1), (0, hi)
    a, b = (lo, hi) if lo >= 0 else (-hi, -lo)
    mid = (1 << ((a.bit_length() + b.bit_length()) // 2)) - 1
    if not a <= mid < b:
        mid = (a + b) // 2
    low, high = (a, mid), (mid + 1, b)
    if lo >= 0:
        return low, high
    return (-high[1], -high[0]), (-low[1], -low[0])


def residue(source, f):
    text = lambda n: source[n.span.start_offset: n.span.end_offset]  # noqa: E731
    params = [(p.name, text(p.type_expr)) for p in f.params]
    if not params or any(not re.fullmatch(r"[iu](8|16|32|64)", t) for _, t in params):
        return "parameters are not integers"
    full = []
    for _, t in params:
        w = int(t[1:])
        full.append((-(1 << (w - 1)), (1 << (w - 1)) - 1) if t[0] == "i" else (0, (1 << w) - 1))
    insert = f.body.span.start_offset

    def proved(box):
        clauses = []
        for (n, t), (lo, hi), (tlo, thi) in zip(params, box, full):
            suffix = t
            if lo > tlo:
                clauses.append(f"    requires({n} >= {lo}{suffix})")
            if hi < thi:
                clauses.append(f"    requires({n} <= {hi}{suffix})")
        status, _ = cc.check(source[:insert] + "\n" + "\n".join(clauses) + "\n" + source[insert:])
        return status is not None and all(s == "PROVED_FARKAS" for _, s in status.get(f.name, [("", "?")]))

    size = lambda box: [hi - lo + 1 for lo, hi in box]  # noqa: E731

    def volume(box):
        v = Fraction(1)
        for s, (tlo, thi) in zip(size(box), full):
            v *= Fraction(s, thi - tlo + 1)
        return v

    queue, good, runs = [list(full)], [], 0
    while queue and runs < BUDGET:
        queue.sort(key=volume, reverse=True)
        box = queue.pop(0)
        runs += 1
        if proved(box):
            good.append(box)
            continue
        widths = size(box)
        i = max(range(len(box)), key=lambda k: widths[k].bit_length())
        if widths[i] <= 1:
            continue
        for half in split(*box[i]):
            queue.append(box[:i] + [half] + box[i + 1:])
    return {"proved_share": float(sum((volume(b) for b in good), Fraction(0))), "boxes": good, "runs": runs,
            "params": params}


def main():
    cc.driver._load_compiler_imports()
    tally = collections.Counter()
    for origin, source, f in unproved_functions():
        r = residue(source, f)
        ens = " and ".join(" ".join(source[e.span.start_offset: e.span.end_offset].split()) for e in f.ensures)
        if isinstance(r, str):
            tally["not attempted"] += 1
            continue
        tally["attempted"] += 1
        shrunk = bool(r["boxes"])
        tally["residue smaller than the domain" if shrunk else "residue is the whole domain"] += 1
        print(f"{f.name:24} proved share {r['proved_share']:.3g}  boxes {len(r['boxes']):2}  "
              f"ensures({ens[:60]})  [{origin}]")
        for box in r["boxes"][:3]:
            print("      no check needed when",
                  " and ".join(f"{lo} <= {n} <= {hi}" for (n, _), (lo, hi) in zip(r["params"], box)))
    print(dict(tally))


if __name__ == "__main__":
    main()
