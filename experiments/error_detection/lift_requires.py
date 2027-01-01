#!/usr/bin/env python3
"""Turn a residue into a proposed ``requires`` and see where the check ends up.

The proposal is the proved box (residue.py) holding the most legal inputs, merged
with its neighbours when one parameter is involved. Nothing is changed in any file:
narrowing a signature is the author's decision.
"""
from __future__ import annotations

import collections
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import residue as rs  # noqa: E402
import residue_check as rck  # noqa: E402

cc = rs.cc


def merged(boxes):
    if not boxes or len(boxes[0]) != 1:
        return boxes
    out = []
    for lo, hi in sorted(b[0] for b in boxes):
        if out and lo <= out[-1][1] + 1:
            out[-1][1] = max(out[-1][1], hi)
        else:
            out.append([lo, hi])
    return [[tuple(x)] for x in out]


def main():
    cc.driver._load_compiler_imports()
    tally = collections.Counter()
    for origin, source, f in rs.unproved_functions():
        r = rs.residue(source, f)
        if isinstance(r, str):
            continue
        tally["unproved functions tried"] += 1
        scored = []
        for box in merged(r["boxes"]):
            out = rck.violations(source, f, [box], per_box=2000)
            if not isinstance(out, str) and int(out[-1].split()[1]) > 0:
                scored.append((int(out[-1].split()[1]), box))
        if not scored:
            tally["no proposal"] += 1
            continue
        box = max(scored, key=lambda x: x[0])[1]
        clauses = []
        for (n, t), (lo, hi) in zip(r["params"], box):
            w = int(t[1:])
            tlo, thi = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if t[0] == "i" else (0, (1 << w) - 1)
            clauses += [f"requires({n} >= {lo}{t})"] if lo > tlo else []
            clauses += [f"requires({n} <= {hi}{t})"] if hi < thi else []
        at = f.body.span.start_offset
        status, codes = cc.check(source[:at] + "\n" + "\n".join(clauses) + "\n" + source[at:])
        calls = len(re.findall(rf"(?<!fn )\b{f.name}\(", source))
        if status is None:
            tally["proposal rejected: a caller is proved to break it" if any(c.startswith("E52") for c in codes)
                  else "proposal does not compile"] += 1
            where = " ".join(codes[:1])
        elif any(x != "PROVED_FARKAS" for _, x in status.get(f.name, [])):
            tally["still unproved with the clause"] += 1
            where = "still unproved"
        elif calls and any(k == "contract_requires" and x != "PROVED_FARKAS"
                           for g, obs in status.items() if g != f.name for k, x in obs):
            left = sum(k == "contract_requires" and x != "PROVED_FARKAS"
                       for g, obs in status.items() if g != f.name for k, x in obs)
            tally["gone from inside, checks left at callers"] += 1
            where = f"{left} check(s) at {calls} call site(s)"
        elif calls:
            tally["gone entirely (callers prove it)"] += 1
            where = f"proved at {calls} call site(s)"
        else:
            tally["gone from inside, one check at the entry (no caller in the program)"] += 1
            where = "entry"
        print(f"{f.name:18} {' '.join(clauses)[:90]:90} -> {where}")
    print(dict(tally))


if __name__ == "__main__":
    main()
