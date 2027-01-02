#!/usr/bin/env python3
"""Indirect reads asked for ahead of time (`zclang/prefetch.py`): same results, same traps."""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source, detect_c_compiler  # noqa: E402

PRELUDE = """
extern "C" { fn putchar(c: i32) -> i32 }

fn print_u64(v: u64) {
    n := v
    for _ in 0..20 {
        _ := putchar(48i32 + i32(n % 10u64))
        n = n / 10u64
    }
    _ := putchar(10i32)
}

struct Item { price: i64, stock: i64 }

fn mix(x: u64) -> u64 {
    h := (x ^ (x >> 31u64)) * 0x9E3779B97F4A7C15u64
    h ^ (h >> 29u64)
}

// long work per row: this is what makes a hint worth it
fn churn(x: u64) -> u64 {
    h := x
    for _ in 0..8 {
        h = mix(h)
    }
    h
}
"""

KERNELS = """
fn gather(const idx: u32[], const tab: u64[]) -> u64 {
    acc: u64 := 0
    outer: for i in 0..idx.len {
        if i > 3000 { break outer }
        v := tab[usize(idx[i])]
        if v % 97u64 == 3u64 { continue }
        acc = churn(acc ^ v)
    }
    acc
}

// hashed key (through a helper), then two dependent reads
fn chain(const keys: u64[], const mid: u32[], const tab: u64[]) -> u64 {
    acc: u64 := 0
    for i in 0..keys.len {
        slot := usize(mix(keys[i])) % usize(mid.len)
        acc = acc +% tab[usize(mid[slot])]
    }
    acc
}

// struct fields, a signed offset the program guards itself, and a write through an index
fn records(const idx: u32[], const items: Item[], hist: u64[]) -> i64 {
    acc: i64 := 0
    for i in 0..idx.len {
        j := i64(idx[i]) - 5
        if j >= 0 {
            acc += items[usize(j)].price + items[(i * i) & 65535].stock + i64(churn(u64(j)) % 7u64)
        }
        hist[usize(idx[i] & 65535u32)] += 1u64
    }
    acc
}

// nested loop: the inner one is planned on its own
fn nested(const idx: u32[], const tab: u64[]) -> u64 {
    acc: u64 := 0
    for i in 0..idx.len {
        for k in 0..4 {
            acc = acc +% tab[(usize(idx[i]) + usize(k)) & 65535]
        }
        acc = acc +% tab[usize(idx[i])]
    }
    acc
}

fn scatter(const idx: u32[], const tab: u64[], out: u64[]) {
    par for i in 0..idx.len {
        out[i] = tab[usize(idx[i])] +% u64(i)
    }
}

// short work and one read per row: the processor keeps up on its own
fn decode(const idx: u32[], const tab: u64[]) -> u64 {
    acc: u64 := 0
    for i in 0..idx.len {
        acc = acc +% tab[usize(idx[i])]
    }
    acc
}

// nothing to do here: sequential access, and a chain where each read needs the previous one
fn plain(const tab: u64[], const next: u32[]) -> u64 {
    acc: u64 := 0
    j: usize := 0
    for i in 0..tab.len {
        acc = acc +% tab[i]
        j = usize(next[j])
    }
    acc +% u64(j)
}
"""

# A bound proved at the end of the body (`j < 16`) does not hold on the first row.
FIRST_ROW = """
fn first_row(const idx: u32[], const tab: u64[], start: usize) -> u64 {
    small := [1u64; 16]
    acc: u64 := 0
    j: usize := start
    for i in 0..idx.len {
        acc = acc ^ churn(tab[usize(idx[i])] ^ acc)
        acc = acc +% small[j]
        j = usize(i & 15)
    }
    acc
}

fn main() -> i32 {
    idx := [0u32; 64]
    tab := [7u64; 64]
    print_u64(first_row(idx, tab, 100000))
    0i32
}
"""

MAIN = """
fn main() -> i32 {
    idx := [0u32; 4096]
    keys := [0u64; 4096]
    out := [0u64; 4096]
    tab := [0u64; 65536]
    mid := [0u32; 65536]
    items := [Item { price: 0, stock: 0 }; 65536]
    hist := [0u64; 65536]
    for i in 0..4096 {
        idx[i] = u32(mix(u64(i)) % 65536u64)
        keys[i] = mix(u64(i) + 17u64)
    }
    for i in 0..65536 {
        tab[i] = mix(u64(i))
        mid[i] = u32(mix(u64(i) + 3u64) % 65536u64)
        items[i] = Item { price: i64(i) * 3, stock: i64(i % 11) }
    }
    print_u64(gather(idx, tab))
    print_u64(chain(keys, mid, tab))
    print_u64(u64(records(idx, items, hist)))
    print_u64(hist[usize(idx[0])])
    print_u64(nested(idx, tab))
    scatter(idx, tab, out)
    print_u64(out[4095])
    print_u64(plain(tab, mid))
    print_u64(decode(idx, tab))
    // an index out of range still traps in the program's own check, not in the hint
    idx[100] = 70000u32
    print_u64(gather(idx, tab))
    0i32
}
"""


def _run(src: str, work: Path, name: str, **kw) -> tuple[str, subprocess.CompletedProcess]:
    binary, c_path = work / name, work / f"{name}.c"
    rc, _, _, _ = compile_source(src, filename=f"{name}.zc", out_bin=str(binary), emit_c_path=str(c_path), **kw)
    assert rc == 0, f"{name}: compile failed"
    return c_path.read_text(encoding="utf-8"), subprocess.run([str(binary)], capture_output=True, text=True)


def _function(c_code: str, name: str) -> str:
    start = next(i for i in range(len(c_code)) if c_code.startswith(f"zc_fn_{name}(", i)
                 and c_code[i:c_code.index("\n", i)].endswith("{"))
    return c_code[start:c_code.index("\n}\n", start)]


def test_same_output_and_same_trap() -> None:
    src = PRELUDE + KERNELS + MAIN
    with tempfile.TemporaryDirectory(prefix="zc_pf_") as td:
        work = Path(td)
        off_c, off = _run(src, work, "off", no_prefetch=True)
        on_c, on = _run(src, work, "on")
        assert "ZC_PF(" not in off_c
        assert off.returncode != 0 and "array index OOB" in off.stderr, off.stderr
        assert (on.stdout, on.returncode, on.stderr) == (off.stdout, off.returncode, off.stderr)

        # Small tables are skipped at run time, so force every hint on and run it under sanitizers.
        # gcc first: a clang install may come without the sanitizer runtime
        cc = detect_c_compiler("gcc" if shutil.which("gcc") else "auto")
        forced = work / "forced"
        subprocess.run([cc, "-std=c11", "-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                        "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-DZC_PF_MIN_BYTES=0",
                        f"-I{REPO_ROOT / 'csrc'}", str(work / "on.c"), "-o", str(forced), "-lpthread", "-lm"],
                       check=True)
        p = subprocess.run([str(forced)], capture_output=True, text=True)
        assert (p.stdout, p.returncode) == (off.stdout, off.returncode), p.stderr

        for name, hints in (("chain", True), ("records", True), ("gather", True), ("decode", False), ("plain", False)):
            assert ("ZC_PF(" in _function(on_c, name)) is hints, f"{name}: expected hints={hints}"


def test_hints_keep_every_bounds_check() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_pf_") as td:
        c_code, p = _run(PRELUDE + FIRST_ROW, Path(td), "first")
        assert "ZC_PF(" in c_code
        assert p.returncode != 0 and "array index OOB" in p.stderr, (p.returncode, p.stderr)


if __name__ == "__main__":
    test_hints_keep_every_bounds_check()
    test_same_output_and_same_trap()
    print("test_prefetch: OK")
