#!/usr/bin/env python3
"""Rows run in groups (`zclang/lanes.py`) must give the bits of rows run one by one.

Each program is built twice, as usual and with `-DZC_NO_LANES`, and both outputs
must match.

    python3 tests/test_lanes.py [--random N] [--seed S] [--cc gcc|clang]
"""

from __future__ import annotations

import argparse
import pathlib
import random
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from test_vulkan_par import HAND_KERNELS, INNER_KERNELS, ZC, program, random_kernel, run  # noqa: E402

SIZES = (1, 15, 16, 17, 31, 32, 33, 63, 64, 127, 128, 129, 161, 257, 4096, 100003)

# Nested branches, the loop variable as a value, neighbours, signed comparisons.
MORE = {
    "nested_if": ("u32", "0u32", "n", """
        x := a[i] ^ i
        if x > b[i] {
            if (x & 3u32) == 0u32 && !(b[i] < k) {
                out[i] = x +% i
            } else if (x & 3u32) == 1u32 || x == k {
                out[i] = out[i] -% b[i]
            }
        } else {
            y := x *% 3u32
            out[i] = y > k ? y >> 3u32 : y << 2u32
        }"""),
    "neighbours": ("u32", "2u32", "n - 3u32", """
        out[i] = a[i - 2u32] +% a[i + 3u32] * b[i - 1u32] +% i"""),
    "signed_compare": ("i32", "0u32", "n", """
        if a[i] < b[i] {
            out[i] = (a[i] >> 5) ^ k
        }
        if out[i] >= k {
            out[i] = out[i] -% b[i]
        }"""),
    "read_back": ("u32", "0u32", "n", """
        out[i] = a[i] +% 1u32
        w := out[i] *% 7u32
        out[i] ^= w
        out[i] += out[i] >> 11u32"""),
}


def build(work: pathlib.Path, name: str, source: str, cc: str, *flags: str):
    src = work / f"{name}.zc"
    src.write_text(source, encoding="utf-8")
    out = work / (name + ("" if not flags else ".plain"))
    c_file = work / (name + ".c")
    extra = ["--cc", cc, *flags, *([] if flags else ["--emit-c", c_file])]
    proc = run([*ZC, src, "-o", out, *extra])
    if proc.returncode != 0:
        raise AssertionError(f"{name}: build failed\n{proc.stdout}{proc.stderr}")
    return out, c_file


def compare(work: pathlib.Path, name: str, source: str, cc: str, *, grouped: bool = True) -> None:
    fast, c_file = build(work, name, source, cc)
    plain, _ = build(work, name, source, cc, "--cflag=-DZC_NO_LANES")
    if ("zl_" in c_file.read_text(encoding="utf-8")) != grouped:
        raise AssertionError(f"{name}: expected grouped rows = {grouped}")
    want, got = run([plain]), run([fast])
    if (want.returncode, want.stdout) != (got.returncode, got.stdout):
        raise AssertionError(
            f"{name}: one by one {want.returncode} {want.stdout!r}, grouped {got.returncode} {got.stdout!r}\n{got.stderr}"
        )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--random", type=int, default=20)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--cc", default="gcc")
    ns = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="zc_lanes_test_") as tmp:
        work = pathlib.Path(tmp)
        for name, (elem, lo, hi, body) in {**HAND_KERNELS, **MORE}.items():
            for size in SIZES:
                if size < 8 and name in ("stencil_u32", "compound_u32", "neighbours"):
                    continue
                source = program(body, elem, lo, hi, size=size)
                if size % 2:  # both loop forms
                    source = source.replace("par(gpu) for", "par for")
                compare(work, f"{name}_{size}", source, ns.cc)
            source = program(body, elem, lo, hi, size=100003).replace("par(gpu) for", "par for")
            compare(work, f"{name}_par", source, ns.cc)
            print(f"[PASS] {name}")

        # The usual 64-bit loop over a slice's length.
        for name, bounds in (
            ("mix_u32", "0..out.len"), ("stencil_u32", "1..out.len - 1"), ("signed_i32", "0..out.len"),
            ("partial_store_u32", "0..out.len"), ("compound_u32", "3..out.len"),
        ):
            elem, lo, hi, body = HAND_KERNELS[name]
            source = program(body, elem, lo, hi, size=100003)
            source = source.replace(f"par(gpu) for i in {lo}..{hi}", f"par for i in {bounds}")
            source = source.replace("- 1u32]", "- 1]").replace("+ 1u32]", "+ 1]")
            compare(work, f"{name}_i64", source, ns.cc)
        print("[PASS] 64-bit loop index")

        rng = random.Random(ns.seed)
        for n in range(ns.random):
            source = program(random_kernel(rng), "u32", "0u32", "n", size=100003)
            if n % 2:
                source = source.replace("par(gpu) for", "par for")
            compare(work, f"random{n}", source, ns.cc)
        print(f"[PASS] {ns.random} random kernels (seed {ns.seed})")

        for name, (elem, lo, hi, sizes, body) in INNER_KERNELS.items():
            for size in sizes:
                source = program(body, elem, lo, hi, size=size)
                if size % 2:
                    source = source.replace("par(gpu) for", "par for")
                compare(work, f"{name}_{size}", source, ns.cc)
            print(f"[PASS] {name}: a loop inside each row")
        for n in range(ns.random):
            source = program(random_kernel(rng, inner=True), "u32", "0u32", "n", size=100003)
            if n % 2:
                source = source.replace("par(gpu) for", "par for")
            compare(work, f"inner{n}", source, ns.cc)
        print(f"[PASS] {ns.random} random kernels with an inner loop (seed {ns.seed})")

        # Loops that may trap are left alone.
        signed = program("        out[i] = a[i] + 1", "i32", "0u32", "n", size=4096)
        compare(work, "signed_add", signed.replace("par(gpu) for", "par for"), ns.cc, grouped=False)
        # Reading past the slice: the grouped code steps aside and the run stops as before.
        past = program("        out[i] = a[i + 1u32]", "u32", "0u32", "n", size=4096)
        compare(work, "past_end", past.replace("par(gpu) for", "par for"), ns.cc)
        print("[PASS] trapping loops are left alone and out-of-bounds still stops")

        # Prove the comparison can fail.
        _, c_file = build(work, "sabotage", program(*_mix(), size=4096), ns.cc)
        text = c_file.read_text(encoding="utf-8")
        head, found, tail = text.partition("ZC_LANES_U(2246822519u)")
        if not found:
            raise AssertionError("sabotage: constant not found in the grouped code")
        c_file.write_text(head + "ZC_LANES_U(2246822521u)" + tail, encoding="utf-8")
        root = pathlib.Path(__file__).resolve().parents[1]
        bad = work / "sabotage.bad"
        proc = run([ns.cc, "-std=c11", "-O2", "-w", f"-I{root / 'csrc'}", c_file,
                    root / "csrc" / "zclang_std_shim.c", "-o", bad, "-lpthread", "-lm", "-ldl"])
        if proc.returncode != 0:
            raise AssertionError(f"sabotage: {proc.stderr}")
        plain, _ = build(work, "sabotage", program(*_mix(), size=4096), ns.cc, "--cflag=-DZC_NO_LANES")
        if run([bad]).stdout == run([plain]).stdout:
            raise AssertionError("sabotage: wrong grouped code was not noticed")
        print("[PASS] a deliberately wrong group is detected")
    print("ALL LANES TESTS PASSED")
    return 0


def _mix():
    elem, lo, hi, body = HAND_KERNELS["mix_u32"]
    return body, elem, lo, hi


if __name__ == "__main__":
    raise SystemExit(main())
