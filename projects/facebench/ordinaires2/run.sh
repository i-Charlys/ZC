#!/bin/sh
# Builds the six programs of the second series in C, Rust and ZC and prints, for each size,
# the median of 5 alternated runs in ms. ZC=path/to/zc ./run.sh [program...]
set -e
cd "$(dirname "$0")"
ZC=${ZC:-zc}
OUT=${OUT:-/tmp/zc-ordinaires}
PROGRAMS=${*:-interp creuses arbre csv lz formes}
mkdir -p "$OUT"
rust() { rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C codegen-units=1 "$@"; }
for p in $PROGRAMS; do
    gcc -O3 -march=native "$p.c" -o "$OUT/$p.c_gcc" -lm
    clang -O3 -march=native "$p.c" -o "$OUT/$p.c_clang" -lm
    rust "$p.rs" -o "$OUT/$p.rust"
    rust -C overflow-checks=on "$p.rs" -o "$OUT/$p.rust_check"
    "$ZC" "$p.zc" --march native --cc gcc -o "$OUT/$p.zc_gcc" >/dev/null
    "$ZC" "$p.zc" --march native --cc clang -o "$OUT/$p.zc_clang" >/dev/null
done
names="c_gcc c_clang rust rust_check zc_gcc zc_clang"
for p in $PROGRAMS; do
    for n in $names; do : > "$OUT/$p.$n.out"; done
    for i in 1 2 3 4 5; do
        for n in $names; do "$OUT/$p.$n" >> "$OUT/$p.$n.out"; done
    done
done
python3 - "$OUT" $PROGRAMS <<'PY'
import statistics, sys
out, programs = sys.argv[1], sys.argv[2:]
names = ["c_gcc", "c_clang", "rust", "rust_check", "zc_gcc", "zc_clang"]
print("programme " + " ".join(names) + " zc/meilleur_c")
for p in programs:
    times, answers = {}, {}
    for n in names:
        for line in open(f"{out}/{p}.{n}.out"):
            key, value = line.split(":")
            if key.endswith("_ms"):
                times.setdefault(key[:-3], {}).setdefault(n, []).append(int(value))
            else:
                answers.setdefault(key, set()).add(int(value))
    for key, cols in times.items():
        med = {n: statistics.median(cols[n]) for n in names}
        ratio = min(med["zc_gcc"], med["zc_clang"]) / max(1, min(med["c_gcc"], med["c_clang"]))
        print(key, " ".join(str(int(med[n])) for n in names), f"{ratio:.2f}",
              "" if len(answers[key]) == 1 else f"ANSWERS DIFFER {answers[key]}")
PY
