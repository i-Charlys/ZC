#!/usr/bin/env python3
"""Soundness check of the prover itself, against the compiled binary.

Random functions are generated, many outside both classes. For every function the
evaluator accepts, its symbolic model must give the same result as the binary on
random and edge inputs. One mismatch means a "proof" could be wrong.

    python3 -I fuzz_classifier.py [batches]
"""
from __future__ import annotations

import pathlib
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import finite_proof as fp  # noqa: E402

PER_BATCH, INPUTS = 60, 200
TYPES = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "i32": 32, "i64": 64}
CT = {t: ("uint" if t[0] == "u" else "int") + f"{w}_t" for t, w in TYPES.items()}


def expr(r, names, t, depth, flavour):
    """A random expression of type ``t`` over ``names`` (name -> type)."""
    w = TYPES[t]
    if depth <= 0 or r.random() < 0.25:
        if r.random() < 0.7:
            n, nt = r.choice(list(names.items()))
            return n if nt == t else f"({n} as {t})"
        top = (1 << (w - 1)) - 1 if t[0] == "i" else (1 << w) - 1
        return f"{r.choice([0, 1, 2, 3, 5, 7, 15, 128, top, r.getrandbits(w - 1)]) & top}{t}"
    sub = lambda: expr(r, names, t, depth - 1, flavour)  # noqa: E731
    if r.random() < 0.08:
        other = r.choice([x for x in TYPES if x[0] == t[0] or flavour == "poly"])
        return f"({expr(r, names, other, depth - 1, flavour)} as {t})"
    unsigned = t[0] == "u"
    if flavour == "bits" and unsigned:
        k = r.randrange(w)
        pick = r.randrange(9)
        if pick < 3:
            return f"({sub()} {r.choice(['^', '&', '|'])} {sub()})"
        if pick == 3:
            return f"({sub()} {r.choice(['<<', '>>'])} {k}{t})"
        if pick == 4:
            return f"(({sub()} & {r.getrandbits(w)}{t}) {r.choice(['^', '|', '+%'])} ({sub()} << {k}{t}))"
        if pick == 5:
            return f"(0{t} -% ({sub()} & 1{t}))"
        if pick == 6:
            return f"({sub()} {r.choice(['*%', '/', '%'])} {1 << k}{t})"
        if pick == 7:
            return f"(~{sub()})"
        c = f"(({sub()} >> {k}{t}) & 1{t}) {r.choice(['==', '!='])} {r.choice([0, 1])}{t}"
        d = r.getrandbits(w)
        x = sub()
        return f"({c} ? ({x} ^ {d}{t}) : {x if r.random() < 0.8 else sub()})"
    ops = ["+%", "-%", "*%"] if unsigned else ["+", "-", "*"]
    if r.random() < 0.06:
        return f"({sub()} {r.choice(['^', '&', '|'])} {sub()})"
    if unsigned and r.random() < 0.08:
        return f"({sub()} << {r.randrange(w)}{t})"
    return f"({sub()} {r.choice(ops)} {sub()})"


def function(r, i):
    flavour = r.choice(["bits", "poly"])
    pool = ["u8", "u16", "u32", "u64"] if flavour == "bits" else list(TYPES)
    t = r.choice(pool)
    names = {f"p{j}": r.choice([t, r.choice(pool)]) for j in range(r.randint(1, 3))}
    params = list(names.items())
    head = ", ".join(f"{n}: {nt}" for n, nt in params)
    lines = [f"pub fn f{i}({head}) -> {t} {{", f"    v := {expr(r, names, t, 2, flavour)}"]
    names = dict(names, v=t)
    if r.random() < 0.4:
        lines += [f"    for k in 0..{r.randint(1, 4)} {{",
                  f"        v = {expr(r, names, t, 2, flavour)}", "    }"]
    if r.random() < 0.3 and flavour == "bits":
        lines += [f"    if (v & 1{t}) != 0{t} {{", f"        v = v ^ {r.getrandbits(8)}{t}", "    }"]
    lines += [f"    {expr(r, names, t, 2, flavour)}", "}"]
    return "\n".join(lines), params, t


def batch(seed):
    r = random.Random(seed)
    fns = [function(r, i) for i in range(PER_BATCH)]
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        while True:  # drop the functions the compiler itself rejects (constant traps)
            (d / "f.zc").write_text("\n".join(f[0] for f in fns if f) + "\n", encoding="utf-8")
            try:
                mod = fp.Module(str(d / "f.zc"))
                break
            except Exception as exc:
                diags = getattr(exc, "diagnostics", None)
                if not diags:
                    return {"seed": seed, "error": str(exc)[:300]}
                line = diags[0].span.start_line
                text = (d / "f.zc").read_text().split("\n")[:line]
                name = next(x for x in reversed(text) if x.startswith("pub fn"))
                fns[int(name.split("f", 2)[2].split("(")[0])] = None
        cases, stats = [], {"affine": 0, "poly": 0, "refused": 0}
        for i, f in enumerate(fns):
            if not f:
                continue
            _, params, ret = f
            accepted = False
            for domain in ("affine", "poly"):
                try:
                    s = fp.Summary(mod, f"f{i}", domain)
                except fp.Reject:
                    continue
                accepted = True
                stats[domain] += 1
                for _ in range(INPUTS):
                    point = []
                    for _, t in params:
                        w = TYPES[t]
                        v = r.choice([r.getrandbits(w), r.randrange(4), (1 << w) - 1 - r.randrange(3),
                                      1 << r.randrange(w)])
                        point.append(fp._signed(v, w, t[0] == "i"))
                    cases.append((i, domain, params, ret, point, s.evaluate(point)[0]))
            stats["refused"] += not accepted
        emit = subprocess.run([sys.executable, str(fp.ROOT / "bin" / "zc"), "f.zc", "--emit-lib", "--emit-c",
                               "m.c", "-o", "m.so"], cwd=d, capture_output=True, text=True)
        if emit.returncode:
            return {"seed": seed, "error": emit.stderr[:300]}
        c = ['#include "m.c"', "#include <setjmp.h>", "#include <signal.h>", "#include <stdio.h>",
             "static sigjmp_buf jb;", "static void trap(int s) { siglongjmp(jb, s); }"]
        for k, (i, _, params, ret, point, _) in enumerate(cases):
            args = ", ".join(f"({CT[t]})(uint64_t){x % 2**64}ull" for (_, t), x in zip(params, point))
            c.append(f"static void c{k}(void) {{ if (sigsetjmp(jb, 1)) {{ puts(\"trap\"); return; }} "
                     f"printf(\"%llu\\n\", (unsigned long long)(uint{TYPES[ret]}_t)zc_fn_f{i}({args})); }}")
        c.append("int main(void) { signal(SIGABRT, trap); signal(SIGILL, trap); signal(SIGTRAP, trap);")
        c += [f"c{k}();" for k in range(len(cases))]
        c.append("return 0; }")
        (d / "h.c").write_text("\n".join(c), encoding="utf-8")
        cc = subprocess.run(["gcc", "-O1", "-w", "-I", str(fp.ROOT / "csrc"), "h.c", "-o", "h", "-lm", "-pthread"],
                            cwd=d, capture_output=True, text=True)
        if cc.returncode:
            return {"seed": seed, "error": cc.stderr[:300]}
        out = subprocess.run([str(d / "h")], capture_output=True, text=True, check=True).stdout.split()
        bad, compared, trapped = [], 0, 0
        for (i, domain, _, _, point, want), got in zip(cases, out):
            if got == "trap":
                trapped += 1
                if domain == "affine":  # the affine class claims to be total
                    bad.append({"fn": fns[i][0], "domain": domain, "point": point, "binary": "trap", "model": want})
                continue
            compared += 1
            if int(got) != want:
                bad.append({"fn": fns[i][0], "domain": domain, "point": point, "binary": int(got), "model": want})
        return {"seed": seed, "stats": stats, "compared": compared, "trapped": trapped, "bad": bad[:3],
                "nbad": len(bad)}


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    with ProcessPoolExecutor() as pool:
        rows = list(pool.map(batch, range(n)))
    errors = [x for x in rows if "error" in x]
    rows = [x for x in rows if "error" not in x]
    tot = {k: sum(x["stats"][k] for x in rows) for k in ("affine", "poly", "refused")}
    bad = [b for x in rows for b in x["bad"]]
    print(f"batches {len(rows)} (failed to run: {len(errors)}), accepted {tot}")
    print(f"compared {sum(x['compared'] for x in rows)} results, trapped {sum(x['trapped'] for x in rows)}, "
          f"MISMATCHES {sum(x['nbad'] for x in rows)}")
    for e in errors[:3]:
        print(e)
    for b in bad[:3]:
        print(b)
    return 1 if bad or errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
