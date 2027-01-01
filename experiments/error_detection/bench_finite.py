#!/usr/bin/env python3
"""Injected bugs: the finite proof against random testing on the compiled code.

Every mutant of an ``impl_*`` in targets.zc is judged by the prover and run in
four ways against ``spec_*``: the proof points, uniform random inputs, edge-biased
random inputs, and inputs drawn from the constants written in the mutant.
"""
from __future__ import annotations

import json
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import finite_proof as fp  # noqa: E402

BUDGET = 1_000_000
SOURCE = (HERE / "targets.zc").read_text(encoding="utf-8")
NAMES = re.findall(r"^pub fn impl_(\w+)\(", SOURCE, re.M)
SIG = re.compile(r"pub fn impl_(\w+)\(([^)]*)\) -> (\w+)")
LITERAL = re.compile(r"(?<![\w.])(0x[0-9A-Fa-f]+|\d+)(u8|u32|u64|i64)\b")
SWAPS = [(" ^ ", " | "), (" | ", " ^ "), (" & ", " | "), (" << ", " >> "), (" >> ", " << "),
         (" +% ", " -% "), (" -% ", " +% "), (" *% ", " +% "), (" + ", " - "), (" - ", " + ")]


def body_of(name):
    start = SOURCE.index(f"pub fn impl_{name}(")
    end = SOURCE.index("\n}\n", start) + 3
    return start, end


def signature(name):
    m = SIG.search(SOURCE[body_of(name)[0]:])
    params = [tuple(p.strip().split(": ")) for p in m.group(2).split(",")]
    return params, m.group(3)


def mutants(name, rng):
    """Yield ``(kind, source)`` for every mutant of ``impl_<name>``."""
    start, end = body_of(name)
    body = SOURCE[start:end]
    head = body.index("{") + 1

    def with_body(b):
        return SOURCE[:start] + b + SOURCE[end:]

    found = []
    for old, new in SWAPS:
        for m in re.finditer(re.escape(old), body[head:]):
            i = head + m.start()
            found.append(("operator", with_body(body[:i] + new + body[i + len(old):])))
    for m in LITERAL.finditer(body, head):
        v, ty = int(m.group(1), 0), m.group(2)
        w = int(ty[1:])
        for nv in {v + 1, v - 1, v ^ (1 << (w // 2))}:
            if 0 <= nv < 1 << w:
                found.append(("constant", with_body(body[: m.start()] + f"{nv}{ty}" + body[m.end():])))
    rng.shuffle(found)
    yield from found[:24]

    for table in sorted(set(re.findall(r"\b([A-Z][A-Z0-9_]+)\[", body))):
        m = re.search(rf"const {table}: (u\d+)\[(\d+)\] := \[([^\]]*)\]", SOURCE)
        ty, entries = m.group(1), m.group(3).split(", ")
        for _ in range(3):
            i, bit = rng.randrange(len(entries)), rng.randrange(int(ty[1:]))
            bad = list(entries)
            bad[i] = f"{int(bad[i][: -len(ty)]) ^ (1 << bit)}{ty}"
            yield "table entry", SOURCE[: m.start(3)] + ", ".join(bad) + SOURCE[m.end(3):]

    params, ret = signature(name)
    args = ", ".join(p for p, _ in params)
    first, ty = params[0]
    w = int(ty[1:])
    magic = rng.getrandbits(w - 1)
    renamed = body.replace(f"fn impl_{name}(", f"fn good_{name}(")
    triggers = [f"{first} == {magic}{ty}"]
    if w == 64:
        triggers.append(f"({first} >> 40u64) == {rng.getrandbits(23)}u64")
    if len(params) > 1:
        triggers.append(f"{first} == {params[1][0]}")
    for cond in triggers:
        wrong = "r ^ 1" + ret
        yield "rare trigger", with_body(
            renamed + f"pub fn impl_{name}({', '.join(': '.join(p) for p in params)}) -> {ret} {{\n"
            f"    r := good_{name}({args})\n    if {cond} {{\n        {wrong}\n    }} else {{\n        r\n    }}\n}}\n")


HARNESS = r"""
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <time.h>
static sigjmp_buf jb;
static void on_trap(int s) { siglongjmp(jb, s); }
static uint64_t st;
static uint64_t rnd(void) {
    uint64_t z = (st += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}
static uint64_t edge(int w) {
    uint64_t r = rnd(), k = rnd() % (uint64_t)w;
    switch (r % 12) {
    case 0: return 0;
    case 1: return 1;
    case 2: return ~0ull;
    case 3: return 1ull << k;
    case 4: return (1ull << k) - 1;
    case 5: return rnd() % 16;
    case 6: return 1ull << (w - 1);
    case 7: return (1ull << (w - 1)) - 1;
    default: return rnd();
    }
}
/* 1 = differs, 0 = agrees or the spec itself traps */
static int differs(const uint64_t *v) {
    static volatile uint64_t want;
    if (sigsetjmp(jb, 1)) return 0;
    want = (uint64_t)@spec@(@args@);
    if (sigsetjmp(jb, 1)) return 1;
    return (uint64_t)@impl@(@args@) != want;
}
int main(void) {
    signal(SIGABRT, on_trap); signal(SIGILL, on_trap); signal(SIGTRAP, on_trap);
    signal(SIGSEGV, on_trap); signal(SIGFPE, on_trap);
    static const int width[@n@] = {@widths@};
    static const uint64_t points[@npoints@][@n@] = {@points@};
    static const uint64_t pool[@npool@] = {@pool@};
    uint64_t v[@n@];
    long found = -1;
    for (long t = 0; t < @npoints@ && found < 0; t++)
        if (differs(points[t])) found = t + 1;
    printf("points %ld 0\n", found);
    for (int mode = 0; mode < 3; mode++) {
        st = 12345 + mode;
        found = -1;
        struct timespec a, b;
        long t;
        clock_gettime(CLOCK_MONOTONIC, &a);
        for (t = 0; t < @budget@ && found < 0; t++) {
            for (int i = 0; i < @n@; i++)
                v[i] = mode == 0 ? rnd() : mode == 1 ? edge(width[i])
                     : (rnd() & 1) ? pool[rnd() % @npool@] : rnd();
            if (differs(v)) found = t + 1;
        }
        clock_gettime(CLOCK_MONOTONIC, &b);
        double s = (double)(b.tv_sec - a.tv_sec) + 1e-9 * (double)(b.tv_nsec - a.tv_nsec);
        printf("%s %ld %.6f\n", mode == 0 ? "uniform" : mode == 1 ? "edge" : "constants", found, s);
    }
    return 0;
}
"""


def run_mutant(job):
    name, kind, source, proof_points = job
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        (d / "m.zc").write_text(source, encoding="utf-8")
        t0 = time.perf_counter()
        try:
            mod = fp.Module(str(d / "m.zc"))
        except Exception as exc:  # does not compile: not a mutant anyone could ship
            return {"target": name, "kind": kind, "compiles": False, "why": str(exc)[:80]}
        front = time.perf_counter() - t0
        t0 = time.perf_counter()
        cert = fp.prove_equal(mod, f"impl_{name}", f"spec_{name}")
        prove = time.perf_counter() - t0
        emit = subprocess.run([sys.executable, str(fp.ROOT / "bin" / "zc"), "m.zc", "--emit-lib",
                               "--emit-c", "m.c", "-o", "m.so"], cwd=d, capture_output=True, text=True)
        if emit.returncode:
            return {"target": name, "kind": kind, "compiles": False, "why": emit.stderr[:80]}
        params, _ = signature(name)
        start = source.index(f"pub fn impl_{name}(")
        lits = [int(x, 0) for x in re.findall(r"(?<![\w.])(0x[0-9A-Fa-f]+|\d+)(?:u8|u32|u64|i64)\b",
                                               source[start:source.index("\n}\n", start)])]
        pool = sorted({(v + k) % 2**64 for v in lits + [0, 1] for k in (-1, 0, 1)})
        fields = {
            "spec": f"zc_fn_spec_{name}", "impl": f"zc_fn_impl_{name}",
            "args": ", ".join(f"({ {'u8': 'uint8_t', 'u32': 'uint32_t', 'u64': 'uint64_t', 'i64': 'int64_t'}[t]})v[{i}]"
                              for i, (_, t) in enumerate(params)),
            "n": len(params), "widths": ", ".join(t[1:] for _, t in params),
            "npoints": len(proof_points),
            "points": ", ".join("{" + ", ".join(f"{x % 2**64}ull" for x in p) + "}" for p in proof_points),
            "npool": len(pool), "pool": ", ".join(f"{x}ull" for x in pool), "budget": BUDGET,
        }
        code = re.sub(r"@(\w+)@", lambda m: str(fields[m.group(1)]), HARNESS)
        (d / "h.c").write_text('#include "m.c"\n' + code, encoding="utf-8")
        cc = subprocess.run(["gcc", "-O2", "-w", "-I", str(fp.ROOT / "csrc"), "h.c", "-o", "h", "-lm", "-pthread"],
                            cwd=d, capture_output=True, text=True)
        if cc.returncode:
            raise RuntimeError(cc.stderr[:600])
        out = subprocess.run([str(d / "h")], capture_output=True, text=True, timeout=600, check=True).stdout
        tests = {}
        for line in out.split("\n")[:4]:
            key, first, secs = line.split()
            tests[key] = {"first_fail": int(first), "seconds": float(secs)}
        return {"target": name, "kind": kind, "compiles": True, "verdict": cert["verdict"],
                "front_seconds": front, "prove_seconds": prove, "tests": tests}


def main():
    rng = random.Random(2027)
    base = fp.Module(str(HERE / "targets.zc"))
    jobs = []
    for name in NAMES:
        cert = fp.prove_equal(base, f"impl_{name}", f"spec_{name}")
        leaves = fp.Summary(base, f"spec_{name}", cert["class"]).in_leaves
        pts = fp.points_for(cert["class"], leaves, cert["degree"])
        jobs.append((name, "correct", SOURCE, pts))
        jobs += [(name, kind, src, pts) for kind, src in mutants(name, rng)]
    with ProcessPoolExecutor() as pool:
        rows = list(pool.map(run_mutant, jobs))
    (HERE / "results_finite.json").write_text(json.dumps(rows, indent=1), encoding="utf-8")
    report(rows)


def report(rows):
    ok = [r for r in rows if r["compiles"]]
    for r in ok:
        # A mutant is a bug if any run shows a difference, or if it hides a trigger by construction.
        r["bug"] = r["kind"] == "rare trigger" or any(t["first_fail"] > 0 for t in r["tests"].values()) \
            or r["verdict"] == "differs"
    unsound = [r for r in ok if r["verdict"].startswith("proved") and r["bug"]]
    correct = [r for r in ok if r["kind"] == "correct"]
    assert all(r["verdict"].startswith("proved") and not r["bug"] for r in correct), "a correct pair failed"
    bugs = [r for r in ok if r["bug"] and r["kind"] != "correct"]
    print(f"mutants compiled: {len(ok) - len(correct)}  rejected by the compiler: {len(rows) - len(ok)}")
    print(f"real bugs: {len(bugs)}  equivalent or never observed: {len(ok) - len(correct) - len(bugs)}")
    print(f"WRONG PROOFS: {len(unsound)}  {[(r['target'], r['kind']) for r in unsound]}")
    for kind in ["operator", "constant", "table entry", "rare trigger", None]:
        sel = [r for r in bugs if kind is None or r["kind"] == kind]
        if not sel:
            continue
        line = f"{kind or 'ALL':13} n={len(sel):3} "
        line += f"| prover: counterexample {sum(r['verdict'] == 'differs' for r in sel):3}, " \
                f"refused {sum(r['verdict'] == 'not_in_class' for r in sel):3} "
        for mode in ("points", "uniform", "edge", "constants"):
            line += f"| {mode} {sum(r['tests'][mode]['first_fail'] > 0 for r in sel):3} "
        print(line)
    dead = [r for r in ok if not r["bug"] and r["kind"] != "correct"]
    print("unobserved mutants by verdict:",
          {v: sum(r["verdict"] == v for r in dead) for v in sorted({r["verdict"] for r in dead})})
    for mode in ("uniform", "edge", "constants"):
        firsts = sorted(r["tests"][mode]["first_fail"] for r in bugs if r["tests"][mode]["first_fail"] > 0)
        if firsts:
            print(f"{mode:9} tests to first failure: median {firsts[len(firsts) // 2]}, max {firsts[-1]}")
    full = [r["tests"]["uniform"]["seconds"] for r in ok if r["tests"]["uniform"]["first_fail"] < 0]
    proofs = sorted(r["prove_seconds"] for r in ok)
    print(f"seconds: proof median {proofs[len(proofs) // 2]:.3f} max {proofs[-1]:.3f}; "
          f"front end median {sorted(r['front_seconds'] for r in ok)[len(ok) // 2]:.3f}; "
          f"{BUDGET} random tests median {sorted(full)[len(full) // 2]:.3f}")


if __name__ == "__main__":
    main()
