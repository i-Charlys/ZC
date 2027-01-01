"""`zc ask FILE FN`: what do the rules of a function fail to pin down?

Small variants of the body are generated. A variant is *covered* when the compiler
or a contract rejects it. For the others, the command looks for the simplest input
on which the variant and the code disagree and asks which answer is intended. Each
answer becomes an `assert` that `zc test` keeps.

A question is never a proof: it only separates the code from the variants tried.
"""

from __future__ import annotations

import argparse
import itertools
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Sequence, Tuple

MAX_MUTANTS = 200
SWAPS = [
    ("+%", "-%"), ("-%", "+%"), ("*%", "+%"), ("<=", "<"), (">=", ">"), ("==", "!="), ("!=", "=="),
    (" + ", " - "), (" - ", " + "), (" * ", " + "), (" < ", " <= "), (" > ", " >= "), ("+=", "-="),
    (" and ", " or "), (" && ", " || "), (" or ", " and "), (" / ", " * "), (" & ", " | "),
    (" | ", " ^ "), (" ^ ", " | "), (" << ", " >> "), (" >> ", " << "),
]
_CLAUSE = re.compile(r"\b(invariant|decreases)\s*\(")
_LITERAL = re.compile(r"(?<![\w.])(0x[0-9A-Fa-f]+|\d+)(u8|u16|u32|u64|i8|i16|i32|i64)?\b")
_C_TYPES = {"bool": "bool", **{f"{s}{w}": f"{'u' if s == 'u' else ''}int{w}_t"
                               for s in "iu" for w in (8, 16, 32, 64)}}


class AskError(Exception):
    pass


def _clause_spans(text: str) -> List[Tuple[int, int]]:
    spans = []
    for m in _CLAUSE.finditer(text):
        depth, i = 1, m.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(text[i], 0)
            i += 1
        spans.append((m.start(), i))
    return spans


def strip_clauses(text: str) -> str:
    """Remove `invariant(...)` / `decreases(...)` clauses from a body."""
    for a, b in reversed(_clause_spans(text)):
        text = text[:a] + text[b:]
    return text


def mutate(body: str, params: Sequence[Tuple[str, str]], ret: str) -> List[str]:
    """Variants of a function body: operators, constants, and trivial answers."""
    skip = _clause_spans(body) + [m.span() for m in re.finditer(r"//[^\n]*", body)]

    def free(i: int) -> bool:
        return not any(a <= i < b for a, b in skip)

    out = []
    for old, new in SWAPS:
        for m in re.finditer(re.escape(old), body):
            if free(m.start()):
                out.append(body[: m.start()] + new + body[m.end():])
    for m in _LITERAL.finditer(body):
        if not free(m.start()):
            continue
        v = int(m.group(1), 0)
        for nv in sorted({v + 1, v - 1, 0} - {v}):
            if nv >= 0:
                out.append(body[: m.start()] + f"{nv}{m.group(2) or ''}" + body[m.end():])
    if ret != "bool":
        out += ["{ 0" + ret + " }", "{ 1" + ret + " }"]
    out += ["{ " + n + " }" for n, t in params if t == ret]
    seen = {body.replace(" ", "")}
    unique = []
    for m in out:
        if m.replace(" ", "") not in seen:
            seen.add(m.replace(" ", ""))
            unique.append(m)
    return unique


class Target:
    def __init__(self, path: str, name: str) -> None:
        from zclang import driver

        driver._load_compiler_imports()
        self.driver = driver
        self.path = pathlib.Path(path).resolve()
        self.source = self.path.read_text(encoding="utf-8")
        prog = driver.parse_source(self.source, filename=str(self.path))
        fn = next((x for x in prog.items if type(x).__name__ == "FnDef" and x.name == name), None)
        if fn is None:
            raise AskError(f"no top-level function `{name}` in {path}")
        self.name, self.fn = name, fn
        self.text = lambda node: self.source[node.span.start_offset: node.span.end_offset]
        if fn.return_type is None:
            raise AskError("the function returns nothing")
        self.params = [(p.name, self.text(p.type_expr)) for p in fn.params]
        self.ret = self.text(fn.return_type)
        bad = [t for t in [self.ret, *(t for _, t in self.params)] if t not in _C_TYPES]
        if bad or not self.params:
            raise AskError(f"only integer and bool parameters and results are supported (found {bad or 'none'})")
        self.body = self.text(fn.body)

    def with_body(self, body: str) -> str:
        a, b = self.fn.body.span.start_offset, self.fn.body.span.end_offset
        return self.source[:a] + body + self.source[b:]

    def verdict(self, source: str) -> str:
        """`compiler`, `contract`, or `open` (compiles, possibly with runtime checks)."""
        try:
            self.driver.compile_source(source, filename=str(self.path), check_only=True, emit_lib=True)
        except Exception as exc:  # any rejection covers the variant
            codes = [d.code for d in getattr(exc, "diagnostics", [])]
            return "contract" if any(c.startswith("E52") for c in codes) else "compiler"
        return "open"


def candidates(target: Target, mutants: Sequence[str], seed: int = 1, limit: int = 30000) -> List[Tuple[int, ...]]:
    """Inputs ordered from the simplest to the most contrived."""
    literals = {int(m.group(1), 0) for text in [target.text(target.fn), *mutants] for m in _LITERAL.finditer(text)}
    rng = random.Random(seed)
    pools, ranges = [], []
    for _, ty in target.params:
        if ty == "bool":
            lo, hi, pool = 0, 1, {0, 1}
        else:
            w = int(ty[1:])
            lo, hi = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if ty[0] == "i" else (0, (1 << w) - 1)
            pool = {0, 1, 2, 3, 7, 10, 100, lo, hi, lo + 1, hi - 1, -1, -2}
            for v in literals:
                pool |= {v - 1, v, v + 1, -v}
            pool |= {1 << k for k in range(4, w, 4)} | {(1 << k) - 1 for k in range(4, w + 1, 4)}
            pool = {v for v in pool if lo <= v <= hi}
        pools.append(sorted(pool, key=lambda v: (abs(v).bit_length(), v < 0, v)))
        ranges.append((lo, hi))
    n = len(pools)
    out = set()
    size = 1
    for p in pools:
        size *= len(p)
    if size <= limit:
        out.update(itertools.product(*pools))
    else:
        small = [p[: max(3, int((limit // 3) ** (1 / n)))] for p in pools]
        out.update(itertools.islice(itertools.product(*small), limit // 3))
        for i, p in enumerate(pools):  # one parameter varies, the others stay small
            for v in p:
                for other in (0, 1):
                    row = [min(max(other, lo), hi) for lo, hi in ranges]
                    row[i] = v
                    out.add(tuple(row))
        while len(out) < limit:
            out.add(tuple(
                rng.choice(pools[i]) if rng.random() < 0.7 else rng.randint(*ranges[i]) for i in range(n)))
    return sorted(out, key=lambda r: (sum(abs(v).bit_length() for v in r), sum(v < 0 for v in r),
                                      [abs(v) for v in r]))


_HARNESS = r"""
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
@callers@
int main(void) {
    signal(SIGABRT, on_sig); signal(SIGILL, on_sig); signal(SIGTRAP, on_sig);
    signal(SIGSEGV, on_sig); signal(SIGFPE, on_sig); signal(SIGALRM, on_sig);
    static int dead[@count@], slow_count[@count@];
    unsigned long long v[@n@];
    long index = -1;
    int slow = 0;
    time_t start = time(NULL);
    while (@scan@) {
        index++;
        if (slow > 100 || time(NULL) - start > 60) break;
        static volatile unsigned long long want;
        int sig;
        if ((sig = sigsetjmp(jb, 1))) { arm(0); slow += sig == SIGALRM; continue; }
        arm(20000);
        if (!legal(v)) { arm(0); continue; }
        want = original(v);
        arm(0);
        for (volatile int k = 0; k < @count@; k++) {
            if (dead[k]) continue;
            if ((sig = sigsetjmp(jb, 1))) {
                arm(0);
                if (sig == SIGALRM && ++slow_count[k] > 3) dead[k] = 1;
                printf("%ld %d trap 1\n", index, k);
                continue;
            }
            arm(20000);
            unsigned long long got = mutants[k](v);
            int held = rule(v, got);
            arm(0);
            if (got != want) printf("%ld %d %llu %d\n", index, k, got, held);
        }
        printf("%ld -1 %llu 1\n", index, want);
    }
    return 0;
}
"""


def run_variants(target: Target, mutants: Sequence[str], inputs: Sequence[Tuple[int, ...]]):
    """Run the code and every variant on every input.

    Returns ``(orig, diffs, broke)``: the code's result by input index, for each
    variant the results that differ (``None`` for a crash), and the variants the
    contract itself catches at run time.
    """
    if os.name == "nt":  # a variant that never ends is stopped by a POSIX timer
        raise AskError("zc ask needs Linux or macOS")
    name, params, ret = target.name, target.params, target.ret
    sig = ", ".join(f"{n}: {t}" for n, t in params)
    reqs = " and ".join(f"({target.text(e)})" for e in target.fn.requires) or "true"
    enss = " and ".join(f"({target.text(e)})" for e in target.fn.ensures) or "true"
    # contracts are stripped from the copies: the harness evaluates them itself
    a, b = target.fn.span.start_offset, target.fn.span.end_offset
    base = strip_clauses(target.source[:a] + f"pub fn {name}({sig}) -> {ret} {target.body}" + target.source[b:])
    extra = [f"pub fn zcask_req({sig}) -> bool {{ {reqs} }}",
             f"pub fn zcask_ens({sig}, result: {ret}) -> bool {{ {enss} }}"]
    for k, body in enumerate(mutants):
        body = re.sub(rf"\b{name}\b(?=\s*\()", f"zcask_m{k}", strip_clauses(body))
        extra.append(f"pub fn zcask_m{k}({sig}) -> {ret} {body}")
    code = base + "\n" + "\n".join(extra) + "\n"
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        c_path = d / "m.c"
        try:
            target.driver.compile_source(code, filename=str(target.path), emit_lib=True,
                                         emit_c_path=str(c_path), out_bin=str(d / "m.so"))
        except Exception as exc:
            raise AskError(f"cannot build the comparison program: {str(exc)[:300]}") from None
        n = len(params)
        args = ", ".join(f"({_C_TYPES[t]})v[{i}]" for i, (_, t) in enumerate(params))
        callers = [
            f"static int legal(const unsigned long long *v) {{ return zc_fn_zcask_req({args}); }}",
            f"static int rule(const unsigned long long *v, unsigned long long r) "
            f"{{ return zc_fn_zcask_ens({args}, ({_C_TYPES[ret]})r); }}",
            f"static unsigned long long original(const unsigned long long *v) "
            f"{{ return (unsigned long long)zc_fn_{name}({args}); }}",
        ]
        for k in range(len(mutants)):
            callers.append(f"static unsigned long long m{k}(const unsigned long long *v) "
                           f"{{ return (unsigned long long)zc_fn_zcask_m{k}({args}); }}")
        callers.append("static unsigned long long (*const mutants[])(const unsigned long long *) = {"
                       + ", ".join(f"m{k}" for k in range(len(mutants))) + "};")
        fields = {"callers": "\n".join(callers), "count": len(mutants), "n": n,
                  "scan": " && ".join(f'scanf("%llu", &v[{i}]) == 1' for i in range(n))}
        harness = re.sub(r"@(\w+)@", lambda m: str(fields[m.group(1)]), _HARNESS)
        (d / "h.c").write_text('#include "m.c"\n' + harness, encoding="utf-8")
        csrc = pathlib.Path(__file__).resolve().parent.parent / "csrc"
        built = subprocess.run([os.environ.get("CC", "cc"), "-O1", "-w", "-D_GNU_SOURCE", "-I", str(csrc),
                                "h.c", "-o", "h", "-lm", "-pthread"], cwd=d, capture_output=True, text=True)
        if built.returncode:
            raise AskError("C compiler failed on the comparison program: " + built.stderr[:300])
        feed = "".join(" ".join(str(x % 2**64) for x in row) + "\n" for row in inputs)
        run = subprocess.run([str(d / "h")], input=feed, capture_output=True, text=True, timeout=120)
    orig: Dict[int, int] = {}
    diffs: List[Dict[int, Optional[int]]] = [{} for _ in mutants]
    broke = set()
    for line in run.stdout.splitlines():
        index, k, value, held = line.split()
        index, k = int(index), int(k)
        if k < 0:
            orig[index] = _value(int(value), ret)
            continue
        diffs[k][index] = None if value == "trap" else _value(int(value), ret)
        if target.fn.ensures and (not int(held) or value == "trap"):
            broke.add(k)
    # a crash line is printed before the input's own line: keep only inputs the code survived
    diffs = [{i: v for i, v in d.items() if i in orig} for d in diffs]
    return orig, diffs, broke


def _value(raw: int, ty: str) -> int:
    if ty == "bool":
        return raw & 1
    w = int(ty[1:])
    raw &= (1 << w) - 1
    return raw - (1 << w) if ty[0] == "i" and raw >> (w - 1) else raw


def plan(target: Target) -> Dict[str, Any]:
    """Every question needed to separate the code from the variants the rules accept."""
    mutants = mutate(target.body, target.params, target.ret)
    stats = {"variants": 0, "rejected_by_compiler": 0, "rejected_by_contract": 0}
    open_ones = []
    for body in mutants[:MAX_MUTANTS]:
        stats["variants"] += 1
        verdict = target.verdict(target.with_body(body))
        if verdict == "open":
            open_ones.append(body)
        else:
            stats[f"rejected_by_{verdict}"] += 1
    result: Dict[str, Any] = {"stats": stats, "questions": [], "silent": [], "mutants": open_ones}
    if not open_ones:
        stats.update(caught_by_contract_at_run_time=0, need_a_question=0, no_difference_found=0)
        return result
    inputs = candidates(target, open_ones)
    orig, diffs, broke = run_variants(target, open_ones, inputs)
    result["silent"] = [k for k, d in enumerate(diffs) if not d and k not in broke]
    left = {k for k, d in enumerate(diffs) if d and k not in broke}
    stats.update(caught_by_contract_at_run_time=len(broke), need_a_question=len(left),
                 no_difference_found=len(result["silent"]))
    while left:
        score: Dict[int, int] = {}
        for k in left:
            for i in diffs[k]:
                score[i] = score.get(i, 0) + 1
        enough = max(score.values()) / 2  # prefer a simple input over the sharpest one
        best = min(i for i in score if score[i] >= enough)
        killed = [k for k in left if best in diffs[k]]
        others = [diffs[k][best] for k in killed]
        other = max(set(others), key=others.count)
        example = next(k for k in killed if diffs[k][best] == other)
        result["questions"].append({"input": inputs[best], "code": orig[best], "other": other,
                                    "killed": len(killed), "variant": _changed(target.body, open_ones[example])})
        left -= set(killed)
    return result


def _changed(before: str, after: str) -> str:
    old, new = before.split("\n"), after.split("\n")
    if len(old) == len(new):
        for a, b in zip(old, new):
            if a != b:
                return f"`{a.strip()}` written `{b.strip()}`"
    return f"body replaced by `{' '.join(after.split())[:60]}`"


def _literal(value: int, ty: str) -> str:
    if ty == "bool":
        return "true" if value else "false"
    if ty[0] == "i" and value == -(1 << (int(ty[1:]) - 1)):
        return f"(-{-(value + 1)}{ty} - 1{ty})"
    return f"{value}{ty}"


def _call(target: Target, row: Sequence[int]) -> str:
    return f"{target.name}({', '.join(_literal(v, t) for v, (_, t) in zip(row, target.params))})"


def _show(value: Optional[int], ty: str) -> str:
    if value is None:
        return "the program stops"
    return ("true" if value else "false") if ty == "bool" else str(value)


def _parse_answer(raw: str, q: Dict[str, Any], ty: str) -> Optional[int]:
    """The intended value, or None to skip."""
    raw = raw.strip()
    if raw.lower() == "a":
        return q["code"]
    if raw.lower() == "b" and q["other"] is not None:
        return q["other"]
    if raw.lower() in ("true", "false") and ty == "bool":
        return int(raw.lower() == "true")
    try:
        return int(raw, 0)
    except ValueError:
        return None


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="zc ask", description="Ask what the rules of a function leave open.")
    ap.add_argument("file")
    ap.add_argument("function")
    ap.add_argument("--list", action="store_true", help="print every question and stop")
    ap.add_argument("--answers", help="comma-separated answers (a, b or a value), instead of typing them")
    ap.add_argument("--save", action="store_true", help="append the answers to the file as a `zc test` case")
    ap.add_argument("--max-questions", type=int, default=8)
    ns = ap.parse_args(list(argv))
    try:
        target = Target(ns.file, ns.function)
        if target.verdict(target.source) != "open":
            raise AskError("the file does not compile")
        result = plan(target)
    except (AskError, OSError) as exc:
        print(f"zc ask: {exc}", file=sys.stderr)
        return 2
    s, questions = result["stats"], result["questions"]
    print(f"{s['variants']} variants of `{target.name}`: {s['rejected_by_compiler']} rejected by the compiler, "
          f"{s['rejected_by_contract']} by a contract proof, {s['caught_by_contract_at_run_time']} by a "
          f"contract at run time, {s['no_difference_found']} never differed, {s['need_a_question']} need an answer.")
    if not questions:
        print("Nothing to ask.")
        return 0
    print(f"{len(questions)} question(s) cover them.")
    given = [x for x in ns.answers.split(",")] if ns.answers else None
    interactive = not ns.list and given is None and sys.stdin.isatty()
    kept: List[str] = []
    wrong = False
    for i, q in enumerate(questions[: ns.max_questions], 1):
        args = ", ".join(f"{n}={_show(v, t)}" for v, (n, t) in zip(q["input"], target.params))
        print(f"\nQuestion {i}/{len(questions)}: {target.name}({args})")
        print(f"  A) {_show(q['code'], target.ret):24} what the code does")
        print(f"  B) {_show(q['other'], target.ret):24} if {q['variant']}   [separates {q['killed']}]")
        if given is not None:
            raw = given[i - 1] if i <= len(given) else ""
        elif interactive:
            raw = input("A, B, the right value, or Enter to skip: ")
        else:
            continue
        answer = _parse_answer(raw, q, target.ret)
        if answer is None:
            continue
        kept.append(f"    assert({_call(target, q['input'])} == {_literal(answer, target.ret)})")
        if answer != q["code"]:
            print(f"  The code returns {_show(q['code'], target.ret)}, you expect {_show(answer, target.ret)}: "
                  "this is a bug. Stopping here, the later questions assumed the code was right.")
            wrong = True
            break
    if kept:
        number = len(re.findall(rf"\bfn test_ask_{target.name}_\d+\b", target.source)) + 1
        block = f"\n// Answers given to `zc ask`.\nfn test_ask_{target.name}_{number}() {{\n" + "\n".join(kept) + "\n}\n"
        if ns.save:
            with target.path.open("a", encoding="utf-8") as fh:
                fh.write(block)
            print(f"\nSaved {len(kept)} answer(s) in {target.path.name}; `zc test` keeps them.")
        else:
            print(f"\nKeep these answers (or rerun with --save):{block}")
    return 1 if wrong else 0
