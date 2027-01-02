#!/bin/sh
# Adds to a kernel tree a KUnit suite, `zcdiff`, that runs each translated
# function and its original C on the same random inputs and compares them.
#
#   usage: difftest.sh <linux>     (after build.sh, and one `make` with it)
#          difftest.sh <linux> off (takes the suite out again)
#
# Needs CONFIG_KUNIT=y. Build the kernel and boot it: the results are in the log.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
linux=$1
dir=$linux/lib/zcdiff
sed -i '/^obj-y += zcdiff\/$/d' "$linux/lib/Makefile"
rm -rf "$dir"
[ "${2:-}" = off ] && exit 0

files="bcd bitrev ctype hexdump math/gcd math/lcm math/int_sqrt math/int_pow
math/int_log math/div64 math/reciprocal_div memweight siphash xxhash crc32
crypto/sha256 crypto/chacha base64 bitmap bsearch sort list_sort llist plist
rbtree timerqueue random32 errseq win_minmax cmdline argv_split memcat_p
lz4/lz4_decompress string"

mkdir -p "$dir"
cp "$here/zcdiff.c" "$here/erase_augmented.c" "$dir"
objs="zcdiff.o erase_augmented.o"
for f in $files; do
	[ -f "$linux/lib/$f.c.orig" ] || { echo "lib/$f.c is not translated" >&2; exit 1; }
	[ -f "$linux/lib/$f.o" ] || { echo "lib/$f.o is not built" >&2; exit 1; }
	name=$(basename "$f")
	# The translation has the same symbols: rename all of them in the original.
	nm -g --defined-only "$linux/lib/$f.o" |
		awk '$2 ~ /^[TDBRWV]$/ && $3 !~ /^__(ksymtab|kstrtab|crc_|export|pfx_|cfi_)/ {
			print "#define " $3 " zcorig_" $3 }' > "$dir/rename_$name.h"
	# An `#undef` in the file (memcmp in string.c) would drop the new name.
	awk 'NR == FNR { renamed[$2] = 1; next }
		{ print } /^#undef / && renamed[$2] { print "#define " $2 " zcorig_" $2 }' \
		"$dir/rename_$name.h" "$linux/lib/$f.c.orig" > "$dir/body_$name.h"
	{
		echo "#include \"rename_$name.h\""
		echo "#include \"body_$name.h\""
	} > "$dir/orig_$name.c"
	objs="$objs orig_$name.o"
	echo "CFLAGS_orig_$name.o := -I\$(srctree)/$(dirname "lib/$f") -I\$(objtree)/lib" >> "$dir/Makefile"
done
# As lib/Makefile builds string.o; and GCC must call what is tested, not its builtins.
echo "CFLAGS_orig_string.o += -ffreestanding -fno-stack-protector" >> "$dir/Makefile"
echo "CFLAGS_zcdiff.o := -fno-builtin" >> "$dir/Makefile"
echo "obj-y += $objs" >> "$dir/Makefile"
echo 'obj-y += zcdiff/' >> "$linux/lib/Makefile"
