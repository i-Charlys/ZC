#!/bin/sh
# usage: run.sh /path/to/original/lib/sort.c
set -eu
here=$(cd "$(dirname "$0")" && pwd)
zc_root=$(cd "$here/../../.." && pwd)
orig=$1
work=$(mktemp -d)
stub="-I$here/stub -DCONFIG_64BIT -DCONFIG_HAVE_EFFICIENT_UNALIGNED_ACCESS"
# x86-64 allows the unaligned word swaps that lib/sort.c relies on.
flags="-O2 -g -fno-strict-aliasing -fsanitize=address,undefined -fno-sanitize=alignment -fno-sanitize-recover=all"

cp "$orig" "$work/sort_orig.c"
gcc -E -D__KERNEL__ $stub "$work/sort_orig.c" -o "$work/sort.i"
PYTHONPATH="$zc_root" python3 -m zclang.c_lift_native64 "$work/sort.i" -o "$work/sort.zc" --format zc
"$zc_root/bin/zc" --emit-lib --emit-c "$work/sort_zc_gen.c" "$work/sort.zc"

# The kernel shim, with the C standard headers in place of the kernel ones.
sed 's|#include <linux/string.h>|#include <linux/types.h>|' \
	"$here/../zclang_rt.h" > "$work/zclang_rt.h"

gcc $flags $stub -Dsort=orig_sort -Dsort_r=orig_sort_r -c "$work/sort_orig.c" -o "$work/orig.o"
gcc $flags $stub -c "$work/sort_zc_gen.c" -o "$work/zc.o"
gcc $flags $stub "$here/difftest.c" "$work/orig.o" "$work/zc.o" -o "$work/difftest"
"$work/difftest"
rm -rf "$work"
