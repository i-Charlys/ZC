#!/bin/sh
# M1 CPU comparison: ./run.sh /path/to/ZC   (a checkout of claude/project-thread-mchrjk)
# Prints the median of the 9 timed calls and the hash (expected 28201923).
set -e
zc=$1; here=$(cd "$(dirname "$0")" && pwd); w=${W:-/tmp/m1bench}; T=${T:-8}; mkdir -p "$w"
ulimit -s unlimited
case $(uname -m) in aarch64|arm64) cpu=-mcpu=native ;; *) cpu=-march=native ;; esac
gcc -O3 $cpu -fopenmp "$here/bench_m1.c" -o "$w/c"
rustc -C opt-level=3 -C target-cpu=native -C codegen-units=1 "$here/bench_m1.rs" -o "$w/rs"
# ZC: `par for` takes 4 packets per core on demand. "static" is the same C with that turned off.
for v in plain lanes; do
    "$zc/bin/zc" "$here/zc_$v.zc" --emit-c "$w/$v.c"
    sed 's/out_chunks == NULL \&\& total >= (uint64_t)nt \* 4u/0/' "$w/$v.c" > "$w/$v-static.c"
    if cmp -s "$w/$v.c" "$w/$v-static.c"; then echo "static edit did not apply"; exit 1; fi
    for m in dynamic static; do
        src=$w/$v.c; [ $m = static ] && src=$w/$v-static.c
        gcc -std=c11 -O3 $cpu -UNDEBUG -fno-trapping-math -fno-math-errno -I"$zc/csrc" \
            "$src" "$zc/csrc/zclang_std_shim.c" -o "$w/zc-$v-$m" -lpthread -lm
    done
done
run() {
    n=$1; shift; "$@" > "$w/o.txt"
    echo "$n $(grep '^ns' "$w/o.txt" | awk '{print $2}' | sort -n | sed -n 5p | awk '{printf "%.1f ms", $1 / 1e6}') $(grep '^hash' "$w/o.txt")"
}
go=$here/go_bench_linux_arm64; [ -x "$go" ] || go=
for v in plain lanes; do
    for m in static dynamic; do
        run "C    $v $m" "$w/c" $v $m $T
        run "Rust $v $m" "$w/rs" $v $m $T
        [ -n "$go" ] && run "Go   $v $m" "$go" $v $m $T
        run "ZC   $v $m" "$w/zc-$v-$m"
    done
done
