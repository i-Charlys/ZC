#!/bin/sh
# Builds the domain benchmarks in the four languages and prints, for each one,
# the median of 5 runs in ms. ZC=path/to/zc ./run.sh
set -e
cd "$(dirname "$0")"
ZC=${ZC:-zc}
OUT=${OUT:-/tmp/zc-domaines}
mkdir -p "$OUT"
build() { start=$(date +%s%N); "$@" >/dev/null; echo "$name $(( ($(date +%s%N) - start) / 1000000 ))" >> "$OUT/compile"; }
: > "$OUT/compile"
name=c_gcc;      build gcc -O3 -march=native d.c -o "$OUT/$name"
name=c_clang;    build clang -O3 -march=native d.c -o "$OUT/$name"
name=rust;       build rustc -C opt-level=3 -C target-cpu=native -C codegen-units=1 d.rs -o "$OUT/$name"
name=rust_check; build rustc -C opt-level=3 -C target-cpu=native -C codegen-units=1 -C overflow-checks=on d.rs -o "$OUT/$name"
name=go;         build env GOAMD64=v3 go build -o "$OUT/$name" go/d.go
name=zc_gcc;     build "$ZC" d.zc --march native --cc gcc -o "$OUT/$name"
name=zc_clang;   build "$ZC" d.zc --march native --cc clang -o "$OUT/$name"
for n in c_gcc c_clang rust rust_check go zc_gcc zc_clang; do
    for i in 1 2 3 4 5; do "$OUT/$n"; done > "$OUT/$n.out"
done
python3 - "$OUT" <<'PY'
import statistics, sys
out = sys.argv[1]
names = ["c_gcc", "c_clang", "rust", "rust_check", "go", "zc_gcc", "zc_clang"]
rows, answers = {}, {}
for n in names:
    ms = None
    for line in open(f"{out}/{n}.out"):
        key, value = line.split(":")
        if key == "ms" or key.endswith("_ms"):
            ms = int(value)
        else:
            rows.setdefault(key, {}).setdefault(n, []).append(ms)
            answers.setdefault(key, set()).add(int(value))
print("domain " + " ".join(names))
for key, cols in rows.items():
    print(key, " ".join(str(int(statistics.median(cols[n]))) if n in cols else "-" for n in names),
          "" if len(answers[key]) == 1 else f"ANSWERS DIFFER {answers[key]}")
print("compile_ms " + " ".join(line.split()[1] for line in open(f"{out}/compile")))
PY
