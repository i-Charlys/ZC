#!/bin/bash
# bench.sh ZSEARCH DIR WORKDIR: search a tree with ripgrep, zsearch and Google
# Code Search (cindex, csearch on PATH), and a zstd tarball read by ripgrep.
# Wall clock in ms, median of five. "cold" drops the page cache first (root).
set -eu
bin=$1 dir=$(cd "$2" && pwd) w=$3
rg=$(type -P rg); mkdir -p "$w"; export CSEARCHINDEX="$w/csearch.idx" LC_ALL=C
TIMEFORMAT=%R
secs() { { time "$@" > /dev/null 2>&1 || true; } 2>&1; }
s=$(secs "$bin" pack "$dir" "$w/tree.zs"); echo "zsearch pack: $s s, $(stat -c %s "$w/tree.zs") bytes, self-contained"
rm -f "$CSEARCHINDEX"; s=$(secs cindex "$dir"); echo "cindex:       $s s, $(stat -c %s "$CSEARCHINDEX") bytes, plus the tree"
tar -C "$dir" -cf - . | zstd -q -6 -f -o "$w/tree.tar.zst"; echo "zstd tarball: $(stat -c %s "$w/tree.tar.zst") bytes"
echo "tree:         $(du -sb "$dir" | cut -f1) bytes"
med() { # med cold|warm command...
    local how=$1; shift
    for _ in 1 2 3 4 5; do
        if [ "$how" = cold ]; then sync; echo 3 > /proc/sys/vm/drop_caches; fi
        secs "$@"
    done | sort -n | sed -n 3p | awk '{printf "%d", $1 * 1000}'
}
regex() { printf '%s' "$1" | sed 's/[][\.*^$+?(){}|]/\\&/g'; }
tarball() { zstd -dcq "$w/tree.tar.zst" | "$rg" -a -F -n -- "$1"; }
for how in warm cold; do
    printf '\n%s, ms\n%-24s %9s %9s %9s %9s %9s\n' $how string lines ripgrep csearch zsearch zstd+rg
    for q in ext4_mb_new_blocks zzqqxxjj 'EXPORT_SYMBOL_GPL(usb_' 'copy_from_user(' 'static int __init' if; do
        n=$("$bin" find "$w/tree.zs" "$q" 2>/dev/null | wc -l)
        printf '%-24s %9d %9s %9s %9s %9s\n' "$q" "$n" \
            "$(med $how "$rg" -F -n --no-ignore --hidden -- "$q" "$dir")" \
            "$(med $how csearch -n -- "$(regex "$q")")" \
            "$(med $how "$bin" find "$w/tree.zs" "$q")" \
            "$(med $how tarball "$q")"
    done
done
