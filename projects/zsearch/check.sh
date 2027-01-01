#!/bin/bash
# check.sh ZSEARCH DIR FILE.zs STRING...: each answer against GNU grep.
bin=$1 dir=${2%/} zs=$3; shift 3
export LC_ALL=C
tmp=$(mktemp -d); bad=0
for q in "$@"; do
    command grep -rIFn -- "$q" "$dir" | sed "s|^$dir/||" | sort > "$tmp/grep"
    "$bin" find "$zs" "$q" 2> "$tmp/stat" | sort > "$tmp/ours"
    if cmp -s "$tmp/grep" "$tmp/ours"; then r=same; else r=DIFFERENT; bad=1; fi
    printf '%-26s %8d lines  %-28s %s\n' "$q" "$(wc -l < "$tmp/ours")" "$(cat "$tmp/stat")" "$r"
done
rm -r "$tmp"; exit $bad
