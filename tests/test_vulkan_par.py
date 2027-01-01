#!/usr/bin/env python3
"""`--vulkan`: a `par(gpu)` loop split between the CPU and Vulkan gives the CPU's bits.

Builds each program twice (plain CPU, and `--vulkan`), runs the Vulkan build with
several shares, and compares the printed hashes. Also checks that the runs really
reached Vulkan, that unsafe loops stay on the CPU, and that the comparison catches
a wrong result.

Needs the Vulkan headers, the loader and a driver (`libvulkan-dev` plus a GPU
driver, lavapipe or VROOOM); without them it prints SKIP. Pick a driver with
`VK_DRIVER_FILES=/path/to/icd.json`.

    python3 tests/test_vulkan_par.py [--random N] [--seed S]
"""

from __future__ import annotations

import argparse
import os
import pathlib
import platform
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC = [sys.executable, str(ROOT / "bin" / "zc")]
SIZES = (1, 255, 256, 257, 4096, 100003)
SHARES = (0, 37, 50, 100, "both", "auto")
CAP = 100016


def program(kernel_body: str, elem: str, lo: str, hi: str, *, size: int, cap: int = CAP) -> str:
    """One kernel over three slices plus a captured scalar, then a hash of the output."""
    conv = "i" if elem == "u32" else "i32(i)"
    mult = "104729" if elem == "u32" else "104729"
    return f"""import "std/io"

fn kernel(out: {elem}[], a: const {elem}[], b: const {elem}[], k: {elem}, n: u32) {{
    par(gpu) for i in {lo}..{hi} {{
{kernel_body}
    }}
}}

fn main() -> i32 {{
    a: {elem}[{cap}] := [..0]
    b: {elem}[{cap}] := [..0]
    out: {elem}[{cap}] := [..0]
    for i in 0..{cap}u32 {{
        a[i] = {conv} *% 7919{elem} -% 40000{elem}
        b[i] = ({conv} *% {mult}{elem}) ^ 1515870810{elem}
        out[i] = {conv} *% 31{elem}
    }}
    kernel(out[0..{size}], a[0..{size}], b[0..{size}], 12345{elem}, {size}u32)
    h := 2166136261u32
    for i in 0..{cap}u32 {{
        h = (h ^ wrap_u32(out[i])) *% 16777619u32
    }}
    print_i64("hash", i64(h))
    0
}}
"""


HAND_KERNELS = {
    "mix_u32": ("u32", "0u32", "n", """
        x := (a[i] *% 2654435761u32) ^ b[i]
        out[i] = (x ^ (x >> 15u32)) *% 2246822519u32"""),
    "stencil_u32": ("u32", "1u32", "n - 1u32", """
        out[i] = a[i - 1u32] +% a[i] +% b[i + 1u32] +% k"""),
    "signed_i32": ("i32", "0u32", "n", """
        x := a[i] >> 7
        y := b[i] << 3
        if x < y {
            out[i] = x -% k
        } else if x > (y >> 9) {
            out[i] = (x & y) | (a[i] ^ k)
        } else {
            out[i] = ~x
        }"""),
    "partial_store_u32": ("u32", "0u32", "n", """
        if (a[i] & 1u32) == 1u32 {
            out[i] ^= b[i] + k
        }"""),
    "compound_u32": ("u32", "3u32", "n", """
        out[i] += a[i] * b[i]
        out[i] *= 2166136261u32"""),
}


# Loops inside a row. (element, first row, last row, sizes, body)
INNER_SIZES = (257, 4096, 100003)
INNER_KERNELS = {
    "all_pairs": ("u32", "0u32", "n", (1, 33, 257, 4096), """
        x := a[i]
        acc := 0u32
        for j in 0u32..n {
            d := x -% a[j]
            acc = acc +% d *% d
        }
        out[i] = acc"""),
    "polynomial": ("u32", "0u32", "n", (1, 31, 32, 33, 100003), """
        x := a[i] | 1u32
        acc := k
        for j in 0u32..17u32 {
            acc = acc *% x +% j
            acc ^= acc >> 7u32
        }
        out[i] = acc"""),
    "two_levels": ("u32", "0u32", "n", INNER_SIZES, """
        acc := a[i]
        for r in 0u32..5u32 {
            base := r *% 16u32
            for j in 0u32..16u32 {
                acc = (acc *% 31u32) ^ a[base + j]
            }
            acc = acc +% b[r] +% i
        }
        out[i] = acc"""),
    "window": ("u32", "0u32", "n - 16u32", INNER_SIZES, """
        acc := 0u32
        for j in 0u32..16u32 {
            acc += a[i + j] *% b[j]
        }
        out[i] = acc"""),
    "strided": ("u32", "0u32", "(n - 32u32) >> 2u32", INNER_SIZES, """
        row := i * 4u32
        acc := 0u32
        for j in 0u32..24u32 {
            acc += a[row + j] ^ b[j * 3u32 + i]
        }
        out[i] = acc"""),
    "branches": ("u32", "0u32", "n", INNER_SIZES, """
        x := a[i]
        acc := 0u32
        count := 0u32
        for j in 3u32..40u32 {
            v := b[j]
            if v < x {
                acc += v
                count += 1u32
            } else if (v & 1u32) == 1u32 {
                acc ^= v +% j
            }
        }
        if count > 10u32 {
            acc = acc *% count
        }
        out[i] = acc"""),
    "store_inside": ("u32", "0u32", "n", INNER_SIZES, """
        if (a[i] & 1u32) == 0u32 {
            for j in 0u32..9u32 {
                out[i] ^= a[j] +% i
                out[i] *= 2654435761u32
            }
        }"""),
    "signed": ("i32", "0u32", "n", INNER_SIZES, """
        x := a[i]
        best := x
        for j in 0u32..25u32 {
            d := x -% b[j]
            if d < best {
                best = d
            }
        }
        out[i] = best +% k"""),
    "never_turns": ("u32", "0u32", "n", INNER_SIZES, """
        acc := a[i]
        for j in 5u32..5u32 {
            acc = acc +% b[j + 100000000u32]
        }
        out[i] = acc"""),
}


def random_kernel(rng: random.Random, *, inner: bool = False) -> str:
    """Random `u32` kernel using only operations the Vulkan path accepts."""
    names = ["a[i]", "b[i]", "k", "i"]

    def expr(depth: int) -> str:
        if depth <= 0 or rng.random() < 0.25:
            if rng.random() < 0.2:
                return f"{rng.randrange(1, 1 << 32)}u32"
            return rng.choice(names)
        if rng.random() < 0.15:
            return f"({expr(depth - 1)} {rng.choice(['<<', '>>'])} {rng.randrange(32)}u32)"
        op = rng.choice(["+%", "-%", "*%", "+", "-", "*", "&", "|", "^"])
        return f"({expr(depth - 1)} {op} {expr(depth - 1)})"

    def cond() -> str:
        return f"{expr(2)} {rng.choice(['==', '!=', '<', '<=', '>', '>='])} {expr(2)}"

    lines = []
    for j in range(rng.randrange(1, 4)):
        lines.append(f"        v{j} := {expr(3)}")
        names.append(f"v{j}")
    if inner:
        turns = rng.randrange(1, 40)
        lines.append(f"        acc := {expr(2)}")
        names.append("acc")
        outside = list(names)
        lines.append(f"        for j in {rng.randrange(3)}u32..{turns}u32 {{")
        names.extend(["j", "a[j]", "b[j]", f"a[j * {rng.randrange(1, 5)}u32 + {rng.randrange(9)}u32]"])
        lines.append(f"            w := {expr(2)}")
        names.append("w")
        lines.append(f"            if {cond()} {{")
        lines.append(f"                acc {rng.choice(['=', '^=', '+=', '*='])} {expr(2)}")
        lines.append("            }")
        lines.append(f"            acc = acc *% 31u32 +% {expr(3)}")
        lines.append("        }")
        names = outside
    lines.append(f"        if {cond()} {{")
    lines.append(f"            out[i] = {expr(4)}")
    lines.append("        } else {")
    lines.append(f"            out[i] {rng.choice(['=', '^=', '+='])} {expr(4)}")
    lines.append("        }")
    return "\n".join(lines)


def run(cmd, **env):
    return subprocess.run(
        [str(c) for c in cmd], capture_output=True, text=True, timeout=600, env={**os.environ, **env}
    )


def build(work: pathlib.Path, name: str, source: str, *, vulkan: bool):
    src = work / f"{name}.zc"
    src.write_text(source, encoding="utf-8")
    out = work / (f"{name}.vk" if vulkan else f"{name}.cpu")
    # The CPU reference runs rows one by one (`zclang/lanes.py` off).
    extra = ["--vulkan", "--emit-c", work / f"{name}.c"] if vulkan else ["--cflag=-DZC_NO_LANES"]
    proc = run([*ZC, src, "-o", out, *extra])
    if proc.returncode != 0:
        raise AssertionError(f"{name}: build failed\n{proc.stdout}{proc.stderr}")
    return out, proc.stderr


def compare(
    work: pathlib.Path, name: str, source: str, *, expect_vulkan: bool, shares=SHARES, pieces: bool = True
) -> None:
    cpu, _ = build(work, f"{name}", source, vulkan=False) if expect_vulkan else (None, "")
    vk, notes = build(work, name, source, vulkan=True)
    want = None
    if cpu is not None:
        proc = run([cpu])
        # A plain build has no GPU to use for `par(gpu)`; some hosts cannot run it at all.
        if proc.returncode == 0:
            want = proc.stdout
    # Each share once whole, then the largest sizes again with results coming back in pieces.
    runs = [(share, "0") for share in shares]
    if expect_vulkan and "size100003" in name:
        runs += [(share, "4096") for share in shares if share in ("both", "auto") or share >= 50]
    for share, chunk in runs:
        # A low floor, so that auto mode sends rows even for these small loops.
        proc = run([vk], ZC_VK_SHARE=str(share), ZC_VK_CHUNK=chunk, ZC_VK_MIN="1024", ZC_VK_WAIT="1", ZC_VK_TRACE="1")
        if proc.returncode != 0:
            raise AssertionError(f"{name} share={share}: exit {proc.returncode}\n{proc.stderr}")
        if want is None:
            if share != 0:
                raise AssertionError(f"{name}: no CPU reference and share 0 was not run first")
            want = proc.stdout
        if proc.stdout != want:
            raise AssertionError(f"{name} share={share}: got {proc.stdout!r}, CPU says {want!r}\n{proc.stderr}")
        used = "vulkan [" in proc.stderr
        # in auto the device may only get its probe, which can be a single piece
        if chunk != "0" and share != "auto" and pieces and "came back in" not in proc.stderr:
            raise AssertionError(f"{name} share={share}: expected pieces\n{proc.stderr}")
        if expect_vulkan and share != "auto" and (share == "both" or share >= 50) and "size100003" in name and not used:
            raise AssertionError(f"{name} share={share}: Vulkan was not used\n{proc.stderr}")
        if not expect_vulkan and used:
            raise AssertionError(f"{name}: should have stayed on the CPU\n{proc.stderr}")


# Rows whose state lives in the slices: any round can run on either side. Each row
# walks its Syracuse sequence, one step a round, until no row is left.
ROUNDS = """import "std/io"

fn step(x: u32[], steps: u32[], n: u32) {
    par(gpu) for i in 0..n {
        v := x[i]
        if v != 1u32 {
            if (v & 1u32) == 0u32 {
                x[i] = v >> 1u32
            } else {
                x[i] = v *% 3u32 +% 1u32
            }
            steps[i] += 1u32
        }
    }
}

fn main() -> i32 {
    x: u32[20000] := [..0]
    steps: u32[20000] := [..0]
    for i in 0..20000u32 {
        x[i] = i +% 1u32
    }
    rounds := 0u32
    for _ in 0..1000 {
        step(x[0..20000], steps[0..20000], 20000u32)
        rounds += 1u32
        left := 0u32
        for i in 0..20000u32 {
            if x[i] != 1u32 {
                left += 1u32
            }
        }
        if left == 0u32 {
            break
        }
    }
    h := 2166136261u32
    for i in 0..20000u32 {
        h = (h ^ steps[i]) *% 16777619u32
    }
    print_i64("rounds", i64(rounds))
    print_i64("hash", i64(h))
    0
}
"""


def vulkan_ready(work: pathlib.Path) -> bool:
    if platform.system() == "Windows" or shutil.which("gcc") is None:
        return False
    probe = program(HAND_KERNELS["mix_u32"][3], "u32", "0u32", "n", size=4096)
    vk, _ = build(work, "probe", probe, vulkan=True)
    proc = run([vk], ZC_VK_SHARE="100", ZC_VK_WAIT="1", ZC_VK_TRACE="1")
    if "vulkan [" in proc.stderr:
        print(proc.stderr.strip().splitlines()[0])
        return True
    print(proc.stderr.strip())
    return False


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--random", type=int, default=20, help="number of random kernels")
    ap.add_argument("--seed", type=int, default=1)
    ns = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="zc_vk_test_") as tmp:
        work = pathlib.Path(tmp)
        if not vulkan_ready(work):
            print("SKIP: no usable Vulkan headers/loader/driver")
            return 0

        for name, (elem, lo, hi, body) in HAND_KERNELS.items():
            for size in SIZES:
                if size < 8 and name in ("stencil_u32", "compound_u32"):
                    continue
                compare(work, f"{name}_size{size}", program(body, elem, lo, hi, size=size), expect_vulkan=True)
            print(f"[PASS] {name}: {len(SIZES)} sizes, shares {SHARES}")

        rng = random.Random(ns.seed)
        for n in range(ns.random):
            source = program(random_kernel(rng), "u32", "0u32", "n", size=100003)
            compare(work, f"random{n}_size100003", source, expect_vulkan=True, shares=(0, 50, 100, "both", "auto"))
        print(f"[PASS] {ns.random} random kernels (seed {ns.seed}), 100003 rows each")

        for name, (elem, lo, hi, sizes, body) in INNER_KERNELS.items():
            for size in sizes:
                # long rows can leave the device fewer rows than one piece
                compare(work, f"{name}_size{size}", program(body, elem, lo, hi, size=size), expect_vulkan=True,
                        pieces=False)
            print(f"[PASS] {name}: a loop inside each row, sizes {sizes}")
        for n in range(ns.random):
            source = program(random_kernel(rng, inner=True), "u32", "0u32", "n", size=100003)
            compare(work, f"inner{n}_size100003", source, expect_vulkan=True, shares=(0, 50, 100, "both", "auto"),
                    pieces=False)
        print(f"[PASS] {ns.random} random kernels with an inner loop (seed {ns.seed})")

        # Long work is cut into several sends, with the same bits.
        elem, lo, hi, _, body = INNER_KERNELS["all_pairs"]
        vk, _ = build(work, "long_sends", program(body, elem, lo, hi, size=4096), vulkan=True)
        want = run([vk], ZC_VK_SHARE="0").stdout
        for budget in ("1000000", "100000", "1"):
            proc = run([vk], ZC_VK_SHARE="100", ZC_VK_BUDGET=budget, ZC_VK_WAIT="1", ZC_VK_TRACE="1")
            if proc.returncode != 0 or proc.stdout != want or "vulkan [" not in proc.stderr:
                raise AssertionError(f"long sends {budget}: {proc.stdout!r} for {want!r}\n{proc.stderr}")
        print("[PASS] a long loop cut into several sends gives the same bits")

        # A read past the end inside the inner loop stops the program as on the CPU.
        past = program("""        acc := 0u32
        for j in 0u32..5000u32 {
            acc = acc +% a[j]
        }
        out[i] = acc""", "u32", "0u32", "n", size=4096)
        vk, _ = build(work, "inner_past_end", past, vulkan=True)
        proc = run([vk], ZC_VK_SHARE="100", ZC_VK_TRACE="1")
        if proc.returncode == 0 or "out of bounds" not in proc.stderr + proc.stdout or "vulkan [" in proc.stderr:
            raise AssertionError(f"inner_past_end: expected a CPU stop, got {proc.returncode}\n{proc.stderr}")
        print("[PASS] an out-of-bounds read in an inner loop stops the program on the CPU")

        # A computation that changes sides between rounds ends on the same bits.
        vk, _ = build(work, "rounds", ROUNDS, vulkan=True)
        cpu = run([vk], ZC_VK_SHARE="0")
        moved = run([vk], ZC_VK_SHARE="vary", ZC_VK_CHUNK="2048", ZC_VK_TRACE="1")
        if cpu.returncode != 0 or moved.returncode != 0 or cpu.stdout != moved.stdout:
            raise AssertionError(f"rounds: {cpu.stdout!r} on the CPU, {moved.stdout!r} moving\n{moved.stderr[-2000:]}")
        sides = {("vulkan [" in line) for line in moved.stderr.splitlines() if line.startswith("zc-vk: cpu [")}
        if sides != {True, False}:
            raise AssertionError(f"rounds: expected both sides, got {sides}")
        rounds_want = cpu.stdout
        # "The card alone" is meant for timings: no call may go to the CPU while the device is set up.
        alone = run([vk], ZC_VK_SHARE="100", ZC_VK_TRACE="1")
        calls = [line for line in alone.stderr.splitlines() if line.startswith("zc-vk: cpu [")]
        if alone.stdout != rounds_want or not calls or any("vulkan [" not in line for line in calls):
            raise AssertionError(f"card alone: {calls[:5]}")
        print("[PASS] ZC_VK_SHARE=100 runs on Vulkan from the first call")
        print(f"[PASS] rows change sides between rounds, same bits ({cpu.stdout.split()[1]} rounds)")

        # Both sides take rows until they meet: each row exactly once, `+=` included.
        for name in ("compound_u32", "mix_u32"):
            elem, lo, hi, body = HAND_KERNELS[name]
            vk, _ = build(work, f"{name}_big", program(body, elem, lo, hi, size=3_000_003, cap=3_000_016), vulkan=True)
            cpu = run([vk], ZC_VK_SHARE="0")
            for least, chunk in (("65536", "262144"), ("256", "4096")):
                for _ in range(5):
                    both = run([vk], ZC_VK_SHARE="both", ZC_VK_MIN=least, ZC_VK_CHUNK=chunk, ZC_VK_WAIT="1",
                               ZC_VK_TRACE="1")
                    if cpu.returncode != 0 or both.returncode != 0 or cpu.stdout != both.stdout:
                        raise AssertionError(f"{name}_big: {cpu.stdout!r} on the CPU, {both.stdout!r} with both\n{both.stderr}")
                    if "vulkan [" not in both.stderr:
                        raise AssertionError(f"{name}_big: Vulkan was not used\n{both.stderr}")
        moved = run([work / "rounds.vk"], ZC_VK_SHARE="auto", ZC_VK_MIN="256", ZC_VK_WAIT="1", ZC_VK_TRACE="1")
        if moved.returncode != 0 or moved.stdout != rounds_want:
            raise AssertionError(f"rounds auto: {moved.stdout!r}, expected {rounds_want!r}\n{moved.stderr[-2000:]}")
        if "auto split:" not in moved.stderr or "vulkan [" not in moved.stderr:
            raise AssertionError(f"rounds auto: zc_split never sent rows\n{moved.stderr[-2000:]}")
        print("[PASS] CPU and Vulkan meeting in the middle give the CPU's bits")

        # A late device run is raced by the CPU on the same rows: `+=` must still
        # apply exactly once, whoever ends first.
        vk, _ = build(work, "race_rounds", ROUNDS, vulkan=True)
        winners = set()
        for patience in ("0", "20000", "300000", "1000000000"):
            proc = run([vk], ZC_VK_SHARE="race", ZC_VK_PATIENCE=patience, ZC_VK_MIN="1", ZC_VK_WAIT="1",
                       ZC_VK_TRACE="1")
            if proc.returncode != 0 or proc.stdout != rounds_want:
                raise AssertionError(f"race {patience}: {proc.stdout!r}, expected {rounds_want!r}\n{proc.stderr[-2000:]}")
            lines = proc.stderr.splitlines()
            winners |= {"cpu" for line in lines if "all of it" in line}
            winners |= {"device" for line in lines if "late run raced" in line and "all of it" not in line}
            if patience == "1000000000" and "late run raced" not in proc.stderr:
                winners.add("device alone")
        if not {"cpu", "device alone"} <= winners:
            raise AssertionError(f"race: expected each side to win sometimes, got {winners}")
        print(f"[PASS] a late device run raced by the CPU: same bits ({sorted(winners)})")

        # By default auto sets the device up on the side: same bits, and a program
        # that ends while that is still going on ends cleanly.
        mix = program(HAND_KERNELS["mix_u32"][3], "u32", "0u32", "n", size=100003)
        vk, _ = build(work, "side_setup", mix, vulkan=True)
        want = run([vk], ZC_VK_SHARE="0").stdout
        for _ in range(20):
            proc = run([vk], ZC_VK_MIN="1024")
            if proc.returncode != 0 or proc.stdout != want:
                raise AssertionError(f"side setup: exit {proc.returncode}, {proc.stdout!r} for {want!r}\n{proc.stderr}")
        moved = run([work / "rounds.vk"], ZC_VK_MIN="256")
        if moved.returncode != 0 or moved.stdout != rounds_want:
            raise AssertionError(f"side setup rounds: {moved.stdout!r}, expected {rounds_want!r}\n{moved.stderr[-2000:]}")
        print("[PASS] setting up on the side: same bits, clean exit 21 times")

        # Signed `+` traps on overflow, which a shader cannot do: CPU only.
        signed = program("        out[i] = a[i] + 1", "i32", "0u32", "n", size=4096)
        compare(work, "signed_add", signed, expect_vulkan=False)
        # An index the compiler cannot bound: CPU only.
        scattered = program("        out[i] = a[(i *% 7u32) % n]", "u32", "0u32", "n", size=4096)
        compare(work, "free_index", scattered, expect_vulkan=False)
        print("[PASS] loops that may trap or index freely stay on the CPU")

        # Reading past the slice must stop the program, exactly like the CPU loop.
        past = program("        out[i] = a[i + 1u32]", "u32", "0u32", "n", size=4096)
        vk, _ = build(work, "past_end", past, vulkan=True)
        proc = run([vk], ZC_VK_SHARE="100", ZC_VK_TRACE="1")
        if proc.returncode == 0 or "out of bounds" not in proc.stderr + proc.stdout or "vulkan [" in proc.stderr:
            raise AssertionError(f"past_end: expected a CPU stop, got {proc.returncode}\n{proc.stderr}")
        print("[PASS] an out-of-bounds read stops the program on the CPU")

        # Prove the comparison can fail: change the constant on the CPU side only.
        source = program(HAND_KERNELS["mix_u32"][3], "u32", "0u32", "n", size=100003)
        vk, _ = build(work, "sabotage", source, vulkan=True)
        c_file = work / "sabotage.c"
        text = c_file.read_text(encoding="utf-8")
        if "2246822519u" not in text:
            raise AssertionError("sabotage: constant not found in the emitted C")
        c_file.write_text(text.replace("2246822519u", "2246822521u"), encoding="utf-8")
        bad = work / "sabotage.bad"
        proc = run(["gcc", "-std=c11", "-O2", "-w", f"-I{ROOT / 'csrc'}", c_file,
                    ROOT / "csrc" / "zclang_std_shim.c", "-o", bad, "-lpthread", "-lm", "-ldl"])
        if proc.returncode != 0:
            raise AssertionError(f"sabotage: {proc.stderr}")
        cpu_out = run([bad], ZC_VK_SHARE="0").stdout
        vk_out = run([bad], ZC_VK_SHARE="100", ZC_VK_WAIT="1").stdout
        if cpu_out == vk_out:
            raise AssertionError("sabotage: a wrong CPU side was not noticed")
        print("[PASS] a deliberately wrong CPU side is detected")
    print("ALL VULKAN TESTS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
