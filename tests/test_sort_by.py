#!/usr/bin/env python3
"""std/sort `sort_by` on any element type: the result is the input reordered, in the
order of the comparator, for the shapes that break quicksorts (sorted, reversed, all
equal, few distinct values, sawtooth). A comparator that is no order at all reaches
the heapsort fallback and must still only reorder, never read out of bounds."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]

PROGRAM = """import "std/io"
import "std/string"
import "std/sort"

struct Item {
    key: i64
    tag: i64
}

fn next(rng: &u64) -> u64 {
    rng = rng *% 6364136223846793005u64 +% 1442695040888963407u64
    rng >> 33u64
}

fn fill(v: Item[], shape: i64, rng: &u64) {
    for i in 0..v.len {
        k := if shape == 0 { i64(next(&rng) % 1000000u64) }
             else if shape == 1 { i }
             else if shape == 2 { v.len - i }
             else if shape == 3 { 7 }
             else if shape == 4 { i64(next(&rng) % 3u64) }
             else { i % 13 }
        v[i] = Item { key: k, tag: i }
    }
}

// every tag once, each still with its key, and no key smaller than the one before
fn check(const before: Item[], const v: Item[], seen: i64[], ordered: bool) -> i64 {
    bad := 0
    for i in 0..v.len { seen[i] = 0 }
    for i in 0..v.len {
        t := v[i].tag
        seen[t] += 1
        if before[t].key != v[i].key { bad += 1 }
        if ordered && i > 0 && v[i].key < v[i - 1].key { bad += 1 }
    }
    for i in 0..v.len { if seen[i] != 1 { bad += 1 } }
    bad
}

fn main() -> i64 {
    v := [Item { key: 0, tag: 0 }; 5000]
    before := [Item { key: 0, tag: 0 }; 5000]
    seen := [0; 5000]
    rng := 12345u64
    bad := 0
    runs := 0
    for n in 0..5001 {
        if n > 70 && n != 127 && n != 128 && n != 129 && n != 1000 && n != 5000 { continue }
        for shape in 0..6 {
            fill(v[0..n], shape, &rng)
            for i in 0..n { before[i] = v[i] }
            sort_by(v[0..n], |a: Item, b: Item| -> bool { a.key < b.key })
            bad += check(before[0..n], v[0..n], seen[0..n], true)
            runs += 1

            // comparators that are no order: always true, never true, a coin toss
            for liar in 0..3 {
                fill(v[0..n], shape, &rng)
                for i in 0..n { before[i] = v[i] }
                sort_by(v[0..n], |a: Item, b: Item| -> bool {
                    if liar == 0 { true } else if liar == 1 { false } else { (((a.tag *% 31 +% b.tag) >> 2) & 1) == 0 }
                })
                bad += check(before[0..n], v[0..n], seen[0..n], false)
                runs += 1
            }
        }
    }
    print_i64(c"bad", bad)
    print_i64(c"runs", runs)

    words := b"pear peach apple app banana  pea"
    spans := [Item { key: 0, tag: 0 }; 16]
    count := 0
    start := 0
    for i in 0..words.len + 1 {
        if i == words.len || words[i] == ' ' {
            spans[count] = Item { key: start, tag: i }
            count += 1
            start = i + 1
        }
    }
    sort_by(spans[0..count], |a: Item, b: Item| -> bool { str_less(words[a.key..a.tag], words[b.key..b.tag]) })
    for i in 0..count {
        h := 0
        for j in spans[i].key..spans[i].tag { h = h *% 256 +% i64(words[j]) }
        print_i64(c"word", h)
    }
    0
}
"""


def main() -> int:
    words = "pear peach apple app banana  pea".split(" ")
    want_words = [int.from_bytes(w.encode(), "big") for w in sorted(words)]
    failed = []
    with tempfile.TemporaryDirectory() as d:
        source = Path(d) / "s.zc"
        source.write_text(PROGRAM)
        for cc in [c for c in ("gcc", "clang") if shutil.which(c)]:
            exe = str(Path(d) / f"s_{cc}")
            build = subprocess.run(ZC + [str(source), "--cc", cc, "-o", exe], cwd=ROOT,
                                   capture_output=True, text=True)
            if build.returncode != 0:
                failed.append(f"{cc}: build: {build.stdout}{build.stderr}")
                continue
            run = subprocess.run([exe], capture_output=True, text=True, timeout=600)
            lines = [line.split(": ") for line in run.stdout.split("\n") if line]
            got = {key: int(value) for key, value in lines if key != "word"}
            got_words = [int(value) for key, value in lines if key == "word"]
            if run.returncode != 0 or got != {"bad": 0, "runs": 1824}:
                failed.append(f"{cc}: rc={run.returncode} {got} {run.stderr[:300]}")
            if got_words != want_words:
                failed.append(f"{cc}: words {got_words} != {want_words}")
    if failed:
        print("\n".join(failed))
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
