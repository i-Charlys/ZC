#!/bin/sh
# Replace lib/sort.c of a configured Linux tree by its ZC translation.
# usage: projects/zc_linux_sort/build.sh /path/to/linux [workdir]
set -eu
zc_root=$(cd "$(dirname "$0")/../.." && pwd)
linux=$(cd "$1" && pwd)
work=${2:-$(mktemp -d)}
mkdir -p "$work"
work=$(cd "$work" && pwd)

# Keep the original so the script can be run again.
[ -f "$linux/lib/sort.c.orig" ] || cp "$linux/lib/sort.c" "$linux/lib/sort.c.orig"
cp "$linux/lib/sort.c.orig" "$linux/lib/sort.c"

make -C "$linux" lib/sort.i >/dev/null
PYTHONPATH="$zc_root" python3 -m zclang.c_lift_native64 "$linux/lib/sort.i" -o "$work/sort.zc" --format zc
"$zc_root/bin/zc" --emit-lib --emit-c "$work/sort_zc_gen.c" "$work/sort.zc"

cp "$work/sort_zc_gen.c" "$zc_root/projects/zc_linux_sort/zclang_rt.h" "$linux/lib/"
{
	echo '// SPDX-License-Identifier: GPL-2.0'
	echo '#include <linux/export.h>'
	echo '#include <linux/sort.h>'
	echo '/* Kernel uint64_t is "unsigned long long"; size_t is "unsigned long". */'
	echo '#define uint64_t unsigned long'
	echo '#define int64_t long'
	echo '#include "sort_zc_gen.c"'
	# From the original, so that EXPORT_SYMBOL_GPL stays GPL.
	grep '^EXPORT_SYMBOL' "$linux/lib/sort.c.orig"
} > "$linux/lib/sort.c"
echo "ZC source: $work/sort.zc"
echo "installed: $linux/lib/sort.c (original in lib/sort.c.orig)"
