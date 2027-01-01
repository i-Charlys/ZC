#!/bin/sh
# ./run.sh [WORKDIR]  — build the four programs, make the two 1 GiB logs, measure.
# Needs gcc (AVX2), cargo, go, 16 GB of RAM; the cold pass needs root.
set -e
here=$(cd "$(dirname "$0")" && pwd); zc=$here/../../bin/zc; w=${1:-/tmp/facebench}; mkdir -p "$w"
gcc -O2 -o "$w/gen" "$here/c/gen.c"
pos=$("$w/gen" "$w/a.log" "$w/b.log")
gcc -O3 -march=native -fopenmp -o "$w/c" "$here/c/bench.c"
(cd "$here/rust" && RUSTFLAGS="-C target-cpu=native" cargo build -q --release --target-dir "$w/rt") && cp "$w/rt/release/bench" "$w/rs"
(cd "$here/go" && GOAMD64=v3 go build -o "$w/go" .)
# --emit-c then gcc by hand: `--emit-lib` alone stops on a -Werror of the generated C
(cd "$here/zc" && "$zc" kernels.zc --emit-lib --emit-c "$w/kernels.c" -o "$w/libk.a" >/dev/null 2>&1) || test -s "$w/kernels.c"
cp "$here/zc/host.c" "$w/"
gcc -std=c11 -O3 -march=native -fno-trapping-math -fno-math-errno -pthread -I"$here/../../csrc" "$w/host.c" -o "$w/zc_bin"
"$zc" "$here/zc/pure.zc" -o "$w/zc_pure" --march native
"$zc" "$here/zc/views.zc" -o "$w/zc_views" --march native --cflag=-mcmodel=large
cd "$w"
for p in c rs go zc_bin; do
    ./$p scan a.log b.log > $p.scan
    ./$p tree a.log b.log "$pos" 4 > $p.tree
    echo "== $p"; grep -hE '^(time|mem)' $p.scan $p.tree
    ./$p tree a.log b.log "$pos" 1 | grep '^time build' | sed 's/build/build_1_thread/'
    for f in scan tree; do grep '^res' $p.$f > $p.$f.res; cmp c.$f.res $p.$f.res; done
done
echo "all four give the same results"
echo "== ZC alone, one thread"; ./zc_pure
echo "== ZC incremental views"; ./zc_views
if [ "$(id -u)" = 0 ]; then
    for p in c rs go zc_bin; do for m in cold-count cold-tree; do
        sync; echo 3 > /proc/sys/vm/drop_caches
        s=$(date +%s%N); ./$p $m a.log > /dev/null; e=$(date +%s%N); echo "cold $p $m $(((e - s) / 1000000)) ms"
    done; done
fi
