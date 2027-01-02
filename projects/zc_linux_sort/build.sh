#!/bin/sh
# Replace C files of a configured Linux tree by their ZC translation.
# usage: projects/zc_linux_sort/build.sh /path/to/linux [workdir] [lib/file.c ...]
# Without files, lib/sort.c. Originals are kept next to them as *.c.orig.
set -eu
zc_root=$(cd "$(dirname "$0")/../.." && pwd)
linux=$(cd "$1" && pwd)
work=${2:-$(mktemp -d)}
mkdir -p "$work"
work=$(cd "$work" && pwd)
shift
[ $# -eq 0 ] || shift
[ $# -gt 0 ] || set -- lib/sort.c

for file in "$@"; do
	base=${file%.c}
	name=$(basename "$base")
	dir=$linux/$(dirname "$file")
	zc=$work/$(echo "$base" | tr / _).zc
	gen=${name}_zc_gen.c

	# Keep the original so the script can be run again.
	[ -f "$linux/$file.orig" ] || cp "$linux/$file" "$linux/$file.orig"
	cp "$linux/$file.orig" "$linux/$file"

	make -C "$linux" "$base.i" >/dev/null
	PYTHONPATH="$zc_root" python3 -m zclang.c_lift_native64 "$linux/$base.i" -o "$zc" --format zc --funsigned-char
	"$zc_root/bin/zc" --emit-lib --emit-c "$dir/$gen" "$zc"

	cp "$zc_root/projects/zc_linux_sort/zclang_rt.h" "$dir/"
	{
		echo '// SPDX-License-Identifier: GPL-2.0'
		# The boot decompressors #include files from lib/ and build their own
		# variant of them: they get the C, the translation is for the kernel.
		echo '#if __INCLUDE_LEVEL__ > 0'
		echo "#include \"$(basename "$file").orig\""
		echo '#else'
		echo '#include <linux/export.h>'
		! grep -q '^NOKPROBE_SYMBOL' "$linux/$file.orig" || echo '#include <asm-generic/kprobes.h>'  # the macro alone: no prototypes
		# ZC has one 64-bit type where C has "long" and "long long", so the
		# headers cannot be included over the definitions: same ABI, other name.
		# A file that only re-exports other files' symbols does need them.
		if ! grep -q '^pub extern "C"' "$zc"; then
			grep -E '^#(include|undef) ' "$linux/$file.orig" | grep -v '<linux/export.h>' || true
		else
			echo '#pragma GCC diagnostic ignored "-Wmissing-prototypes"'
		fi
		echo "#include \"$gen\""
		# From the original, so that EXPORT_SYMBOL_GPL stays GPL; only the
		# symbols this configuration exports (some sit under #if).
		exported=$(sed -n 's|^// export: ||p;s|^// EXPORT_SYMBOL[_A-Z]*(\(.*\))$|\1|p' "$zc")
		grep -E '^(EXPORT_SYMBOL|NOKPROBE_SYMBOL)' "$linux/$file.orig" | while IFS= read -r line; do
			symbol=${line#*\(}
			symbol=${symbol%%\)*}
			case $line in
			NOKPROBE*) echo "$line" ;;
			*) ! echo "$exported" | grep -qx "$symbol" || echo "$line" ;;
			esac
		done | awk -F'[(,)]' '!/^EXPORT/ || !seen[$2]++'  # #if branches repeat them
		echo '#endif'
	} > "$linux/$file"
	echo "ZC source: $zc"
	echo "installed: $linux/$file (original in $file.orig)"
done
