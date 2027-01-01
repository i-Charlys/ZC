#!/usr/bin/env python3
"""How many questions does `zc ask` need on real functions? Usage: ask_stats.py DIR..."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from zclang import ask, driver  # noqa: E402


def jobs(dirs):
    driver._load_compiler_imports()
    seen = set()
    for d in dirs:
        for path in sorted(pathlib.Path(d).resolve().rglob("*.zc")):
            if "experiments" in path.parts:
                continue
            src = path.read_text(encoding="utf-8", errors="replace")
            try:
                prog = driver.parse_source(src, filename=str(path))
            except Exception:
                continue
            for item in prog.items:
                if type(item).__name__ != "FnDef" or item.name == "main" or item.name.startswith("test_"):
                    continue
                text = src[item.span.start_offset: item.span.end_offset]
                key = hashlib.sha256(text.encode()).hexdigest()
                if key not in seen:
                    seen.add(key)
                    yield str(path), item.name


def run(job):
    path, name = job
    try:
        target = ask.Target(path, name)
        if target.verdict(target.source) != "open":
            return {"fn": name, "file": path, "skip": "file does not compile alone"}
        res = ask.plan(target)
    except ask.AskError as exc:
        return {"fn": name, "file": path, "skip": str(exc)[:60]}
    except Exception as exc:
        return {"fn": name, "file": path, "skip": f"{type(exc).__name__}: {exc}"[:60]}
    return {"fn": name, "file": path, "questions": len(res["questions"]), **res["stats"]}


def main(dirs):
    with ProcessPoolExecutor() as pool:
        rows = list(pool.map(run, jobs(dirs)))
    (HERE / "results_ask.json").write_text(json.dumps(rows, indent=1), encoding="utf-8")
    done = [r for r in rows if "skip" not in r]
    skipped = {}
    for r in rows:
        if "skip" in r:
            skipped[r["skip"][:45]] = skipped.get(r["skip"][:45], 0) + 1
    print(f"functions seen {len(rows)}, handled {len(done)}")
    print("skipped:", sorted(skipped.items(), key=lambda x: -x[1])[:8])
    q = sorted(r["questions"] for r in done)
    print(f"questions per function: median {q[len(q) // 2]}, 90th percentile {q[int(len(q) * .9)]}, max {q[-1]}")
    print("distribution:", {n: q.count(n) for n in sorted(set(q))})
    for k in ("variants", "rejected_by_compiler", "rejected_by_contract", "caught_by_contract_at_run_time",
              "need_a_question", "no_difference_found"):
        print(f"  {k}: {sum(r.get(k, 0) for r in done)}")
    for r in sorted(done, key=lambda r: -r["need_a_question"])[:14]:
        print(f"  {r['fn']:28} variants {r['variants']:3} need answer {r['need_a_question']:3} "
              f"questions {r['questions']:2}  {pathlib.Path(r['file']).name}")


if __name__ == "__main__":
    main(sys.argv[1:])
