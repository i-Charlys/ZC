#!/bin/sh
# Does the order in which files are read change the time? One command:
#   ./run.sh [--dir DIR] [--mb 2048] [--small-mb 1024] [--rounds 3] [--written shuffled]
# It writes only in a folder of its own under DIR (default: here) and removes it.
# Needs a C compiler; python3 as well for the ZC column. No sudo, nothing installed.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$here/../..
build=$(mktemp -d "${TMPDIR:-/tmp}/readshape-build-XXXXXX")
trap 'rm -rf "$build"' EXIT
flags="-O3 -pthread"
cc -march=native -E -x c /dev/null >/dev/null 2>&1 && flags="$flags -march=native"
if (cd "$build" && "$root/bin/zc" "$here/kernel.zc" --emit-lib --emit-c "$build/kernel.c" >"$build/zc.log" 2>&1) &&
   cc $flags -I "$root/csrc" -DWITH_ZC -I "$build" "$here/bench.c" -o "$build/bench" 2>"$build/cc.log"; then
    :
else
    echo "ZC column skipped, the ZC kernel did not build here:"
    head -n 5 "$build/zc.log" "$build/cc.log" 2>/dev/null || true
    cc $flags "$here/bench.c" -o "$build/bench"
fi
"$build/bench" --check
"$build/bench" "$@"
