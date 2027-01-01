#!/usr/bin/env python3
"""The computed blind spot on the same injected bugs as bench_finite.py.

Also: the soundness check of both engines against the compiled binaries, and the
ring test where the complete point set is too large to run.
"""
from __future__ import annotations

import collections
import json
import pathlib
import random
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from math import comb

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bench_finite as bf  # noqa: E402
import exact  # noqa: E402
import finite_proof as fp  # noqa: E402
import fuzz_classifier as fz  # noqa: E402


def judge(job):
    name, kind, source = job
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "m.zc"
        p.write_text(source, encoding="utf-8")
        try:
            mod = fp.Module(str(p))
        except Exception:
            return None
        t0 = time.perf_counter()
        bdd = exact.bdd_compare(mod, f"impl_{name}", f"spec_{name}")
        t1 = time.perf_counter()
        ring = exact.ring_compare(mod, f"impl_{name}", f"spec_{name}", seed=1)
        return {"target": name, "kind": kind, "bdd": bdd[0], "bdd_seconds": t1 - t0, "ring": ring[0],
                "why": bdd[1] if bdd[0] == "unknown" else None,
                "differing": str(bdd[1]) if bdd[0] != "unknown" else None,
                "total_bits": bdd[2].bit_length() - 1 if bdd[0] != "unknown" else None,
                "witness": bdd[3] if bdd[0] == "differs" else None}


def fuzz_engines(seed):
    """Random functions: the diagram evaluated at a point must equal the binary."""
    r = random.Random(1000 + seed)
    fns = [fz.function(r, i) for i in range(40)]
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        while True:
            (d / "f.zc").write_text("\n".join(f[0] for f in fns if f) + "\n", encoding="utf-8")
            try:
                mod = fp.Module(str(d / "f.zc"))
                break
            except Exception as exc:
                line = exc.diagnostics[0].span.start_line
                head = (d / "f.zc").read_text().split("\n")[:line]
                bad = next(x for x in reversed(head) if x.startswith("pub fn"))
                fns[int(bad.split("f", 2)[2].split("(")[0])] = None
        cases = []
        for i, f in enumerate(fns):
            if not f:
                continue
            _, params, ret = f
            try:
                dg = exact.Diagrams(mod, f"f{i}")
                dg.dom.m.limit = 60_000
                out, trap = dg.run(f"f{i}")
            except (fp.Reject, RecursionError):
                continue
            m = dg.dom.m
            for _ in range(60):
                point, assign = [], {}
                for j, (_, t) in enumerate(params):
                    w = fz.TYPES[t]
                    v = r.choice([r.getrandbits(w), r.randrange(4), (1 << w) - 1 - r.randrange(3), 1 << r.randrange(w)])
                    point.append(v)
                    assign.update({dg.index[(j, k)]: v >> k & 1 for k in range(w)})

                def ev(n):
                    while n > 1:
                        n = m.hi[n] if assign.get(m.var[n]) else m.lo[n]
                    return n

                want = "trap" if ev(trap) else str(sum(ev(b) << k for k, b in enumerate(out)))
                cases.append((i, params, ret, point, want))
        subprocess.run([sys.executable, str(fp.ROOT / "bin" / "zc"), "f.zc", "--emit-lib", "--emit-c", "m.c",
                        "-o", "m.so"], cwd=d, capture_output=True, check=True)
        c = ['#include "m.c"', "#include <setjmp.h>", "#include <signal.h>", "#include <stdio.h>",
             "static sigjmp_buf jb;", "static void trap(int s) { siglongjmp(jb, s); }"]
        for k, (i, params, ret, point, _) in enumerate(cases):
            args = ", ".join(f"({fz.CT[t]})(uint64_t){x}ull" for (_, t), x in zip(params, point))
            c.append(f'static void c{k}(void) {{ if (sigsetjmp(jb, 1)) {{ puts("trap"); return; }} printf("%llu\\n", '
                     f"(unsigned long long)(uint{fz.TYPES[ret]}_t)zc_fn_f{i}({args})); }}")
        c.append("int main(void) { signal(SIGABRT, trap); signal(SIGILL, trap); signal(SIGTRAP, trap);")
        c += [f"c{k}();" for k in range(len(cases))] + ["return 0; }"]
        (d / "h.c").write_text("\n".join(c), encoding="utf-8")
        subprocess.run(["gcc", "-O1", "-w", "-I", str(fp.ROOT / "csrc"), "h.c", "-o", "h", "-lm", "-pthread"],
                       cwd=d, check=True)
        out = subprocess.run([str(d / "h")], capture_output=True, text=True, check=True).stdout.split()
    return len(cases), sum(got != case[4] for got, case in zip(out, cases))


def big_polynomials():
    """Where the point set explodes: n x n determinants, Leibniz against Laplace."""
    rows = []
    with tempfile.TemporaryDirectory() as td:
        for n in (3, 4, 5, 6):
            names = [f"m{i}{j}" for i in range(n) for j in range(n)]
            sig = ", ".join(f"{x}: u64" for x in names)

            def leibniz(row, cols, sign):
                if row == n:
                    yield sign, []
                    return
                for k, c in enumerate(cols):
                    for s, term in leibniz(row + 1, cols[:k] + cols[k + 1:], sign * (-1) ** k):
                        yield s, [f"m{row}{c}"] + term

            def laplace(row, cols):
                if len(cols) == 1:
                    return f"m{row}{cols[0]}"
                out = ""
                for k, c in enumerate(cols):
                    op = "" if not out else (" +% " if k % 2 == 0 else " -% ")
                    out += f"{op}m{row}{c} *% ({laplace(row + 1, cols[:k] + cols[k + 1:])})"
                return out

            body = "\n".join(f"    r = r {'+%' if s > 0 else '-%'} {' *% '.join(t)}"
                             for s, t in leibniz(0, list(range(n)), 1))
            src = (f"pub fn spec({sig}) -> u64 {{\n    r := 0u64\n{body}\n    r\n}}\n"
                   f"pub fn good({sig}) -> u64 {{\n    {laplace(0, list(range(n)))}\n}}\n")
            bad = src.replace("pub fn good(", "pub fn bad(").split("pub fn bad(")[1]
            bad = "pub fn bad(" + bad.replace("m00 *%", "(m00 +% 1u64) *%", 1)
            p = pathlib.Path(td) / f"det{n}.zc"
            p.write_text(src + bad, encoding="utf-8")
            mod = fp.Module(str(p))
            t0 = time.perf_counter()
            good = exact.ring_compare(mod, "good", "spec")
            seconds = time.perf_counter() - t0
            wrong = exact.ring_compare(mod, "bad", "spec")
            rows.append((n, n * n, comb(n * n + n, n), good[0], good[2] if good[0] == "equal" else good[1],
                         wrong[0], seconds))
    return rows


def main():
    rng = random.Random(2027)
    jobs = []
    for name in bf.NAMES:
        jobs.append((name, "correct", bf.SOURCE))
        jobs += [(name, kind, src) for kind, src in bf.mutants(name, rng)]
    with ProcessPoolExecutor() as pool:
        judged = list(pool.map(judge, jobs))
        fuzz = list(pool.map(fuzz_engines, range(30)))
    print(f"fuzz: {sum(a for a, _ in fuzz)} points, {sum(b for _, b in fuzz)} mismatches with the binary")
    old = {}
    finite = json.loads((HERE / "results_finite.json").read_text())
    assert [(j[0], j[1]) for j in jobs] == [(r["target"], r["kind"]) for r in finite]  # same seed, same mutants
    pairs = [(r, f) for r, f in zip(judged, finite) if r and f["compiles"]]
    rows = [r for r, _ in pairs]
    for r, f in pairs:
        r["found_by_test"] = any(f["tests"][m]["first_fail"] > 0 for m in ("uniform", "edge", "constants"))
    (HERE / "results_exact.json").write_text(json.dumps(rows, indent=1), encoding="utf-8")
    correct = [r for r in rows if r["kind"] == "correct"]
    print("correct pairs:", {r["target"]: r["bdd"] for r in correct})
    mut = [r for r in rows if r["kind"] != "correct"]
    print("mutants by diagram verdict:", dict(collections.Counter(r["bdd"] for r in mut)))
    print("  diagram says equal but a test found a difference:",
          sum(r["bdd"] == "equal" and r["found_by_test"] for r in mut))
    print("  ring says equal but a test found a difference:",
          sum(r["ring"] == "equal" and r["found_by_test"] for r in mut))
    missed = [r for r in mut if r["kind"] == "rare trigger" and not r["found_by_test"]]
    print(f"bugs no random test found: {len(missed)}; diagrams give a witness for "
          f"{sum(r['bdd'] == 'differs' for r in missed)}")
    for r in missed:
        n = int(r["differing"]) if r["bdd"] == "differs" else None
        print(f"  {r['target']:9} {r['bdd']:8}",
              f"{n} inputs of 2^{r['total_bits']}  witness {r['witness']}" if n else r["why"])
    secs = sorted(r["bdd_seconds"] for r in rows if r["bdd"] != "unknown")
    print(f"diagram seconds: median {secs[len(secs) // 2]:.3f}, max {secs[-1]:.2f}")
    print("unknown because:", dict(collections.Counter(r["why"] for r in rows if r["bdd"] == "unknown")))
    print("determinants (n, variables, points needed, ring verdict, error bound, mutant, seconds):")
    for row in big_polynomials():
        print("  ", row)


if __name__ == "__main__":
    main()
