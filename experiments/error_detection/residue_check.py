#!/usr/bin/env python3
"""Run the compiled code inside every box residue.py called proved.

An input there that breaks the ``ensures`` would be a soundness bug of the verifier.
"""
from __future__ import annotations

import pathlib
import random
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import residue as rs  # noqa: E402
from zclang.ask import _C_TYPES, strip_clauses  # noqa: E402

cc = rs.cc


def violations(source, f, boxes, per_box=20000):
    """Inputs of a proved box whose result breaks the ensures, or a reason string."""
    text = lambda n: source[n.span.start_offset: n.span.end_offset]  # noqa: E731
    params = [(p.name, text(p.type_expr)) for p in f.params]
    ret = text(f.return_type)
    sig = ", ".join(f"{n}: {t}" for n, t in params)
    ens = " and ".join(f"({text(e)})" for e in f.ensures)
    req = " and ".join(f"({text(e)})" for e in f.requires) or "true"
    code = strip_clauses(source[: f.span.start_offset] + f"pub fn {f.name}({sig}) -> {ret} {text(f.body)}"
                         + source[f.span.end_offset:])
    code += f"\npub fn zc_ens({sig}, result: {ret}) -> bool {{ {ens} }}\npub fn zc_req({sig}) -> bool {{ {req} }}\n"
    rng = random.Random(5)
    rows = []
    for box in boxes:
        ends = [sorted({lo, hi, min(lo + 1, hi), max(hi - 1, lo), min(max(0, lo), hi)}) for lo, hi in box]
        for k in range(per_box):
            rows.append(tuple(
                rng.choice(ends[i]) if k % 3 == 0 else
                rng.randint(lo, hi) if k % 3 == 1 else
                min(hi, lo + (1 << rng.randrange(64)) - 1) if k % 2 else max(lo, hi - (1 << rng.randrange(64)) + 1)
                for i, (lo, hi) in enumerate(box)))
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        try:
            cc.driver.compile_source(code, filename="m.zc", emit_lib=True, emit_c_path=str(d / "m.c"),
                                     out_bin=str(d / "m.so"))
        except Exception as exc:
            return f"cannot build: {str(exc)[:80]}"
        n = len(params)
        args = ", ".join(f"({_C_TYPES[t]})v[{i}]" for i, (_, t) in enumerate(params))
        scan = " && ".join(f'scanf("%llu", &v[{i}]) == 1' for i in range(n))
        (d / "h.c").write_text(f"""#include "m.c"
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
static sigjmp_buf jb;
static void on_sig(int s) {{ siglongjmp(jb, s); }}
int main(void) {{
    signal(SIGABRT, on_sig); signal(SIGILL, on_sig); signal(SIGTRAP, on_sig); signal(SIGFPE, on_sig);
    unsigned long long v[{n}];
    long bad = 0, ran = 0, trapped = 0;
    while ({scan}) {{
        if (sigsetjmp(jb, 1)) {{ trapped++; continue; }}
        if (!zc_fn_zc_req({args})) continue;
        {_C_TYPES[ret]} r = zc_fn_{f.name}({args});
        ran++;
        if (!zc_fn_zc_ens({args}, r) && bad++ < 3) printf("bad {" ".join(["%lld"] * n)}\\n", {", ".join(f"(long long)v[{i}]" for i in range(n))});
    }}
    printf("done %ld %ld %ld\\n", ran, bad, trapped);
    return 0;
}}
""", encoding="utf-8")
        built = subprocess.run(["gcc", "-O1", "-w", "-I", str(cc.ROOT / "csrc"), "h.c", "-o", "h", "-lm", "-pthread"],
                               cwd=d, capture_output=True, text=True)
        if built.returncode:
            return "C: " + built.stderr[:80]
        feed = "".join(" ".join(str(x % 2**64) for x in r) + "\n" for r in rows)
        out = subprocess.run([str(d / "h")], input=feed, capture_output=True, text=True, timeout=120).stdout
    return out.strip().split("\n")


def main():
    cc.driver._load_compiler_imports()
    total = useful_fns = 0
    for origin, source, f in rs.unproved_functions():
        r = rs.residue(source, f)
        if isinstance(r, str):
            continue
        total += 1
        useful, vacuous, bad, legal = 0, 0, [], 0
        for box in r["boxes"]:
            out = violations(source, f, [box], per_box=3000)
            if isinstance(out, str):
                print(f.name, out)
                break
            ran = int(out[-1].split()[1])
            useful += ran > 0
            vacuous += ran == 0
            legal += ran
            bad += out[:-1]
        useful_fns += useful > 0
        print(f"{f.name:20} {origin:44} proved boxes with legal inputs {useful:2}, without any {vacuous:2}, violations {bad[:2]}")
    print(f"attempted {total}; residue really smaller than the legal domain for {useful_fns}")


if __name__ == "__main__":
    main()
