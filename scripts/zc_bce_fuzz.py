#!/usr/bin/env python3
"""Fuzz the run-time checks the compiler removes.

Random functions walk a slice with integer counters, guards that may or may
not be enough, and writes that may break what the guards established. Others
index a grid as `row * width + column` with strides and loop bounds that may
be empty, too large or close to the ends of i64. Each one
is built with AddressSanitizer and UndefinedBehaviorSanitizer. It may return or
stop on a ZC check. A sanitizer report means a check was removed that was
needed.

    python3 scripts/zc_bce_fuzz.py --count 500 --seed 1
"""

from __future__ import annotations

import argparse
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name
I64_MAX = 9223372036854775807
LEN = 64


def _value(rng: random.Random) -> str:
    return str(rng.choice([0, 1, 5, 15, 16, 47, 48, 49, 63, 64, 65, 200, I64_MAX - 1, I64_MAX]))


def _step(rng: random.Random, names: list[str]) -> str:
    v = rng.choice(names)
    return rng.choice(
        [
            f"{v} += 1",
            f"{v} += 1",
            f"{v} += 2",
            f"{v} += 16",
            f"{v} += lit",
            f"{v} += i64(src[{v}])",
            f"{v} -= 1",
            f"{v} += -1",
            f"{v} = q",
            f"{v} = p - {v}",
            f"{v} = {v} +% q",
            f"{v} = {rng.choice(names)}",
            f"bump(&{v}, q)",
            f"{v}.bump(q)",
            "shrink(&out)",
        ]
    )


def _guard(rng: random.Random, names: list[str]) -> str:
    v = rng.choice(names)
    return rng.choice(
        [
            f"{v} < sn",
            f"{v} < q",
            f"{v} <= sn",
            f"{v} < 64",
            f"{v} >= 0 and {v} < sn",
            f"{v} + 16 <= sn",
            f"{v} + 16 <= sn and {rng.choice(names)} + 16 <= dn",
            f"q > {v}",
            f"{v} != sn",
        ]
    )


def _access(rng: random.Random, names: list[str]) -> str:
    v, w = rng.choice(names), rng.choice(names)
    return rng.choice(
        [
            f"total = total +% i64(src[{v}])",
            f"dst[{v}] = 1u8",
            f"out[{v}] = 1u8",
            f"u8x16_store(dst, {v}, u8x16_load(src, {w}))",
            f"total = total +% i64(src[{v} + 1])",
        ]
    )


def _block(rng: random.Random, names: list[str], depth: int, pad: str) -> list[str]:
    out: list[str] = []
    for _ in range(rng.randint(1, 4)):
        kind = rng.random()
        if kind < 0.35:
            out.append(pad + _step(rng, names))
        elif kind < 0.65:
            out.append(pad + _access(rng, names))
        elif kind < 0.75:
            flip = rng.choice([">= sn", ">= q", ">= 64", "> sn", "< 0"])
            out.append(f"{pad}if {rng.choice(names)} {flip} {{ {rng.choice(['break', 'continue'])} }}")
        elif depth < 2 and rng.random() < 0.12:
            # a write that runs later than it is written
            out.append(pad + "if true {")
            out.append(f"{pad}    defer {{ {_step(rng, names)} }}")
            out += _block(rng, names, depth + 1, pad + "    ")
            out.append(pad + "}")
        elif depth < 2 and rng.random() < 0.15:
            v = rng.choice(names)
            out.append(f"{pad}while {v} < {rng.choice(['sn', 'q', '64'])} and total < 4000 {{")
            out += _block(rng, names, depth + 1, pad + "    ")
            out.append(f"{pad}    {v} += {rng.choice([1, 1, 2])}")
            out.append(f"{pad}    total = total +% 1")
            out.append(pad + "}")
        elif depth < 2:
            if rng.random() < 0.7:
                out.append(f"{pad}if {_guard(rng, names)} {{")
                out += _block(rng, names, depth + 1, pad + "    ")
                out.append(pad + "}")
            else:
                v = rng.choice(names)
                out.append(f"{pad}for _k{depth} in 0..4 {{")
                out.append(f"{pad}    if {v} >= {rng.choice(['sn', 'q', '64'])} {{ break }}")
                out += _block(rng, names, depth + 1, pad + "    ")
                out.append(pad + "}")
        else:
            out.append(pad + _step(rng, names))
    return out


def _grid_index(rng: random.Random, i: str, j: str, row: str) -> str:
    return rng.choice(
        [
            f"{i} * s + {j}",
            f"{i} * s + {j}",
            f"{j} * s + {i}",
            f"s * {i} + {j}",
            f"{i} * s + {j} - off",
            f"({i} + off) * s + {j}",
            f"({i} - off) * s + {j}",
            f"{i} * s + {j} * off",
            f"{i} * s + {j} + 1",
            f"{i} * 8 + {j}",
            f"{row} + {j}",
        ]
    )


def _grid_program(rng: random.Random) -> str:
    def span() -> tuple[str, str]:
        return rng.choice(
            [
                ("0", "4"), ("0", "8"), ("0", "8"), ("1", "7"), ("0", "9"), ("5", "5"), ("3", "0"),
                (str(I64_MAX - 3), str(I64_MAX)),
                (f"-{I64_MAX} - 1", f"-{I64_MAX} + 2"),
                (f"-{I64_MAX} - 1", f"-{I64_MAX} - 1"),
                ("0", f"-{I64_MAX} - 1"),
            ]
        )

    def stride() -> str:
        return rng.choice(
            ["0", "1", "4", "8", "8", "8", "9", "64", "-1", "-8", str(I64_MAX), str(I64_MAX // 2), str(2**62), f"-{I64_MAX}"]
        )

    def access(pad: str) -> list[str]:
        idx = _grid_index(rng, "i", "j", "row")
        body = rng.choice([f"total = total +% i64(src[{idx}])", f"dst[{idx}] = 1u8", f"dst[{idx}] = src[{idx}]"])
        if rng.random() < 0.25:
            return [f"{pad}if j < {rng.choice(['2', '8', 'off'])} {{ {body} }}"]
        return [pad + body]

    lines = [
        "fn run(src: const u8[], dst: u8[], w: i64, off: i64, a: i64, b: i64, c: i64, d: i64) -> i64 {",
        "    total := 0",
        "    s := w",
        "    for i in a..b {",
        f"        row := {rng.choice(['i * s', 'i * w', 'i * 8', 'i * s + off'])}",
    ]
    mutate = rng.choice(["s += 1", "s += off", "s *= 2", "s = off"]) if rng.random() < 0.2 else None
    if mutate and rng.random() < 0.5:
        lines.append("        " + mutate)
    if rng.random() < 0.3:
        lines.append(f"        total = total +% i64(src[{rng.choice(['row', 'i * s', 'i * s + off'])}])")
    lines.append("        for j in c..d {")
    for _ in range(rng.randint(1, 3)):
        lines += access("            ")
    if mutate and mutate not in "\n".join(lines):
        lines.append("            " + mutate)
    lines += ["        }", "    }", "    total", "}", "", "fn main() -> i32 {"]
    (a, b), (c, d) = span(), span()
    off = rng.choice(["0", "0", "1", "3", "-1", str(I64_MAX), f"-{I64_MAX}"])
    lines += [
        f"    x := [{rng.choice([1, 2, 7])}u8; {LEN}]",
        f"    y := [0u8; {LEN}]",
        f"    r := run(x, y, {stride()}, {off}, {a}, {b}, {c}, {d})",
        "    if r == 1234567 { return 0 }",
        "    0",
        "}",
    ]
    return "\n".join(lines) + "\n"


def program(seed: int) -> str:
    rng = random.Random(seed)
    if rng.random() < 0.4:
        return _grid_program(rng)
    names = ["s", "d"][: rng.randint(1, 2)]
    lines = [
        "fn bump(x: &i64, k: i64) {",
        "    x = k",
        "}",
        "",
        "fn shrink(x: &u8[]) {",
        "    x = x[0..(x.len / 2)]",
        "}",
        "",
        "fn run(src: const u8[], dst: u8[], p: i64, q: i64) -> i64 {",
        "    out := dst",
        "    sn := i64(src.len)",
        "    dn := i64(dst.len)",
    ]
    for n in names:
        lines.append(f"    {n} := {rng.choice(['0', '0', '0', 'p', 'q'])}")
    lines += ["    total := 0", "    lit := 1", "    for _x in 0..24 {"]
    if rng.random() < 0.7:
        lines.append(f"        if {names[0]} >= {rng.choice(['sn', 'q', 'dn'])} {{ break }}")
    lines += _block(rng, names, 0, "        ")
    lines += ["    }", "    total +% " + " +% ".join(names), "}", "", "fn main() -> i32 {"]
    lines += [
        f"    a := [{rng.choice([1, 2, 7, 15])}u8; {LEN}]",
        f"    b := [0u8; {LEN}]",
        f"    r := run(a, b, {_value(rng)}, {_value(rng)})",
        "    if r == 1234567 { return 0 }",  # keep `r` used
        "    0",
        "}",
    ]
    return "\n".join(lines) + "\n"


def run_one(seed: int) -> tuple[str, int, str]:
    src = program(seed)
    with tempfile.TemporaryDirectory(prefix="zc_bce_") as td:
        d = Path(td)
        (d / "p.zc").write_text(src, encoding="utf-8")
        cc = subprocess.run(
            [sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE), "--sanitize", "ubasan"],
            capture_output=True, text=True, timeout=300,
        )
        if cc.returncode != 0:
            return "rejected", seed, cc.stderr[:400]
        try:
            got = subprocess.run(
                [str(d / EXE)], capture_output=True, text=True, timeout=30,
                env={**os.environ, "ASAN_OPTIONS": "detect_leaks=0"},
            )
        except subprocess.TimeoutExpired:
            return "slow", seed, ""
        if "runtime error:" in got.stderr or "Sanitizer" in got.stderr:
            return "finding", seed, got.stderr[:1500]
        return ("returned" if got.returncode == 0 else "stopped"), seed, got.stderr[:200]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--count", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    ap.add_argument("--show", type=int, help="print the program of one seed and stop")
    args = ap.parse_args()
    if args.show is not None:
        print(program(args.show), end="")
        return 0
    seen: dict[str, int] = {}
    findings: list[tuple[int, str]] = []
    first_rejection = ""
    with ThreadPoolExecutor(args.jobs) as pool:
        for kind, seed, text in pool.map(run_one, range(args.seed, args.seed + args.count)):
            seen[kind] = seen.get(kind, 0) + 1
            if kind == "finding":
                findings.append((seed, text))
            if kind == "rejected" and not first_rejection:
                first_rejection = f"seed {seed}: {text}"
    print(f"{args.count} programs: " + ", ".join(f"{k}={v}" for k, v in sorted(seen.items())))
    if seen.get("rejected", 0) > args.count // 2:
        print(first_rejection)
        return 1
    for seed, text in findings[:5]:
        print(f"--- seed {seed}\n{text}")
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
