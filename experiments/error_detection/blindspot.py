#!/usr/bin/env python3
"""Blind-spot map: which mutants does each check let through?

For every contracted function with a fully proved ``ensures`` (contracts_corpus),
mutate its body and record the verdict of the compiler and of the static proof.
Mutants that still compile are then run next to the original:

* ``witness``: an input allowed by ``requires`` gives a different result, so the
  mutant is not equivalent (a proof of non-equivalence);
* ``runtime``: on some input the ``ensures`` is false or the program traps, which is
  what the contract catches when it is kept as a run-time check.

No witness does not prove equivalence unless finite_proof says so.
"""
from __future__ import annotations

import collections
import json
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import contracts_corpus as cc  # noqa: E402
import finite_proof as fp  # noqa: E402
from zclang.ask import mutate, strip_clauses  # noqa: E402

INPUTS = 100_000


HARNESS = r"""
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <sys/time.h>
#include <time.h>
static sigjmp_buf jb;
static void on_sig(int s) { siglongjmp(jb, s); }
static void arm(long usec) {
    struct itimerval t = {{0, 0}, {0, usec}};
    setitimer(ITIMER_REAL, &t, 0);
}
static uint64_t st = 99;
static uint64_t rnd(void) {
    uint64_t z = (st += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}
static const int64_t pool[] = {@pool@};
static uint64_t draw(void) {
    uint64_t r = rnd();
    const uint64_t n = sizeof pool / sizeof *pool;
    switch (r % @modes@) {
    case 0: return (uint64_t)pool[rnd() % n];
    case 1: return rnd() % 16;
    case 2: return (uint64_t)-(int64_t)(rnd() % 16);
    case 3: return rnd() % 300;
    case 4: return rnd() % 11000;
    case 5: return 1ull << (rnd() % 64);
    case 6: return (1ull << (rnd() % 64)) - 1;
    default: return rnd();
    }
}
int main(void) {
    signal(SIGABRT, on_sig); signal(SIGILL, on_sig); signal(SIGTRAP, on_sig);
    signal(SIGSEGV, on_sig); signal(SIGFPE, on_sig); signal(SIGALRM, on_sig);
    long used = 0, witness = 0, runtime = 0;
    static volatile int falsified = 0;
    int hangs = 0, slow = 0;
    time_t start = time(NULL);
    for (long t = 0; t < @inputs@ && used < 20000 && hangs < 5 && slow < 200 && !(witness && runtime); t++) {
        if ((t & 63) == 0 && time(NULL) - start > 8) break;
        @decls@
        static volatile int ok; static volatile uint64_t a, b;
        ok = 0;
        int first;
        if ((first = sigsetjmp(jb, 1))) { arm(0); slow += first == SIGALRM; continue; }   /* illegal or slow input */
        arm(20000);
        if (!(@req@)) { arm(0); continue; }
        a = (uint64_t)zc_fn_@name@(@args@);
        arm(0);
        used++;
        int sig;
        if ((sig = sigsetjmp(jb, 1))) {               /* only the mutant fails */
            arm(0);
            if (sig == SIGALRM) hangs++;
            if (!witness) witness = t + 1;
            if (!runtime) runtime = t + 1;
            continue;
        }
        arm(20000);
        b = (uint64_t)zc_fn_mut_@name@(@args@);
        if (a != b && !witness) witness = t + 1;
        if (!(@ens@)) { if (!runtime) runtime = t + 1; falsified = 1; }
        arm(0);
    }
    printf("%ld %ld %ld %d\n", used, witness, runtime, falsified);
    return 0;
}
"""


def executable_harness(source, f, mutant_body, d):
    """Run original against mutant. Returns ``(used, witness, runtime)`` or a reason string."""
    name = f.name
    head = source[f.span.start_offset: f.body.span.start_offset]
    params = [(p.name, source[p.type_expr.span.start_offset: p.type_expr.span.end_offset]) for p in f.params]
    ret = source[f.return_type.span.start_offset: f.return_type.span.end_offset]
    scalar = {"bool": "bool", **{f"{s}{w}": f"{'u' if s == 'u' else ''}int{w}_t"
                                   for s in "iu" for w in (8, 16, 32, 64)}}
    if ret not in scalar or any(t not in scalar for _, t in params):
        return "parameters are not scalars"
    expr = lambda e: source[e.span.start_offset: e.span.end_offset]  # noqa: E731
    sig = ", ".join(f"{n}: {t}" for n, t in params)
    reqs = " and ".join(f"({expr(e)})" for e in f.requires) or "true"
    enss = " and ".join(f"({expr(e)})" for e in f.ensures)
    orig_body = strip_clauses(source[f.body.span.start_offset: f.body.span.end_offset])
    mut_body = re.sub(rf"\b{name}\b(?=\s*\()", f"mut_{name}", strip_clauses(mutant_body))
    # keep every other item of the program, minus functions that could drag their contracts in
    others = []
    prog = fp.driver.parse_source(source, filename="m.zc")
    for item in prog.items:
        kind = type(item).__name__
        if kind in ("ConstDef", "StructDef", "EnumDef"):
            others.append(source[item.span.start_offset: item.span.end_offset])
    text = "\n".join(others) + f"""
pub fn {name}({sig}) -> {ret} {orig_body}
pub fn mut_{name}({sig}) -> {ret} {mut_body}
pub fn req_{name}({sig}) -> bool {{ {reqs} }}
pub fn ens_{name}({sig}, result: {ret}) -> bool {{ {enss} }}
"""
    (d / "h.zc").write_text(text, encoding="utf-8")
    emit = subprocess.run([sys.executable, str(fp.ROOT / "bin" / "zc"), "h.zc", "--emit-lib", "--emit-c", "m.c",
                           "-o", "m.so"], cwd=d, capture_output=True, text=True)
    if emit.returncode:
        return "harness does not compile: " + " ".join(emit.stderr.split())[:90]
    loops = bool(re.search(r"\b(while|for)\b", orig_body + mut_body)) or f"{name}(" in orig_body
    lits = [int(x) for x in re.findall(r"(?<![\w.])(\d+)(?:u8|u16|u32|u64|i32|i64)?\b", head + orig_body + mut_body)]
    pool = sorted({v + k for v in lits + [0] for k in (-2, -1, 0, 1, 2) if abs(v) < 2**62})
    args = ", ".join(f"({scalar[t]})v{i}" for i, (_, t) in enumerate(params))
    fields = {
        "name": name, "inputs": INPUTS, "pool": ", ".join(f"{x}ll" for x in pool),
        "modes": 5 if loops else 9,  # no huge values when the function loops
        "decls": " ".join(f"uint64_t v{i} = draw();" for i in range(len(params))),
        "args": args,
        "req": f"zc_fn_req_{name}({args})",
        "ens": f"zc_fn_ens_{name}({args}, ({scalar[ret]})b)",
    }
    code = re.sub(r"@(\w+)@", lambda m: str(fields[m.group(1)]), HARNESS)
    (d / "h.c").write_text('#include "m.c"\n' + code, encoding="utf-8")
    built = subprocess.run(["gcc", "-O1", "-w", "-D_GNU_SOURCE", "-I", str(fp.ROOT / "csrc"), "h.c", "-o", "h",
                            "-lm", "-pthread"], cwd=d, capture_output=True, text=True)
    if built.returncode:
        return "C harness failed: " + built.stderr[:200]
    try:
        out = subprocess.run([str(d / "h")], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                             timeout=40, check=True).stdout
    except subprocess.TimeoutExpired:
        return "harness timed out"
    used, witness, runtime, falsified = map(int, out.split())
    result = {"used": used, "witness": witness, "runtime": runtime, "equivalent": False,
              "false_ensures": bool(falsified)}
    if not witness:
        try:
            cert = fp.prove_equal(fp.Module(str(d / "h.zc")), f"mut_{name}", name)
            result["equivalent"] = cert["verdict"] == "proved_equal"
        except Exception:
            pass
    return result


def run_function(job):
    origin, source, name = job
    fp.driver._load_compiler_imports()
    prog = fp.driver.parse_source(source, filename="m.zc")
    f = next(x for x in prog.items if type(x).__name__ == "FnDef" and x.name == name)
    a, b = f.body.span.start_offset, f.body.span.end_offset
    params = [(p.name, source[p.type_expr.span.start_offset: p.type_expr.span.end_offset]) for p in f.params]
    ret = source[f.return_type.span.start_offset: f.return_type.span.end_offset]
    rows = []
    for mutant in mutate(source[a:b], params, ret):
        status, codes = cc.check(source[:a] + mutant + source[b:])
        row = {"origin": origin, "fn": name, "mutant": mutant}
        if status is None:
            row["static"] = "violated" if any(c.startswith("E52") for c in codes) else "compiler"
        else:
            row["static"] = "proof_lost" if any(s != "PROVED_FARKAS" for obs in status.values()
                                                for _, s in obs) else "still_proved"
            with tempfile.TemporaryDirectory() as td:
                row["run"] = executable_harness(source, f, mutant, pathlib.Path(td))
        rows.append(row)
    return rows


def main():
    fp.driver._load_compiler_imports()
    jobs, stats = cc.corpus()
    with ProcessPoolExecutor() as pool:
        rows = [r for rs in pool.map(run_function, jobs) for r in rs]
    (HERE / "results_blindspot.json").write_text(json.dumps(rows, indent=1), encoding="utf-8")
    report(rows, jobs, stats)


def report(rows, jobs, stats):
    print(stats, "-> functions mutated:", len(jobs), " mutants:", len(rows))
    static = collections.Counter(r["static"] for r in rows)
    print("static verdicts:", dict(static))
    ran = [r for r in rows if isinstance(r.get("run"), dict)]
    print("ran next to the original:", len(ran), " could not run:",
          dict(collections.Counter(r["run"][:40] for r in rows if isinstance(r.get("run"), str))))
    for kind in ("proof_lost", "still_proved"):
        sel = [r for r in ran if r["static"] == kind]
        w = [r for r in sel if r["run"]["witness"]]
        print(f"{kind:13} ran {len(sel):3} | different behaviour {len(w):3} "
              f"(of which caught by the contract at run time {sum(bool(r['run']['runtime']) for r in w):3}) "
              f"| proved equivalent {sum(r['run']['equivalent'] for r in sel):3} "
              f"| no difference found {sum(not r['run']['witness'] and not r['run']['equivalent'] for r in sel):3}")
    unsound = [r for r in ran if r["static"] == "still_proved" and r["run"]["false_ensures"]]
    print(f"still proved but the ensures is false when run (verifier bug): {len(unsound)}")
    for r in unsound[:4]:
        print("   ", r["fn"], " ".join(r["mutant"].split())[:90])
    weak = collections.defaultdict(list)
    for r in ran:
        if r["static"] == "still_proved" and r["run"]["witness"]:
            weak[(r["origin"], r["fn"])].append(r["mutant"])
    runnable = {(r["origin"], r["fn"]) for r in ran}
    print(f"weak contracts (a different program is still proved): {len(weak)} of {len(runnable)} runnable functions")
    for (origin, fn), ms in sorted(weak.items()):
        print(f"  {fn:22} {len(ms):3} mutants  e.g. {' '.join(ms[0].split())[:80]}   [{origin}]")


if __name__ == "__main__":
    main()
