#!/bin/sh
# bench.sh WORKDIR: each view of a 1 GiB log against the tool that writes a
# real file, with answers prepared as the log is written. Milliseconds, wall clock. Linux, fuse3.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
w=$1; mkdir -p "$w/mnt" "$w/plain"; rm -rf "$w/store"
cc -O3 -o "$w/gen" "$here/gen.c"
"$w/gen" 1073741824 7 > "$w/big.log" 2>/dev/null
ZCFS_AHEAD=1 python3 "$here/zcfs.py" "$here/rules.zc" "$w/store" "$w/mnt" > "$w/daemon.log" 2>&1 &
i=0; while ! mountpoint -q "$w/mnt"; do i=$((i+1)); [ $i -lt 100 ] || { cat "$w/daemon.log"; exit 1; }; sleep 0.2; done
m=$w/mnt; p=$w/plain
once() { s=$(date +%s%N); sh -c "$1" >/dev/null; e=$(date +%s%N); echo $(( (e - s) / 1000000 )); }
t() { label=$1; shift; sync; printf '%-58s %9d ms\n' "$label" "$(once "$*")"; }
# the same, for what can be repeated: median of five
t5() { label=$1; shift; sync; printf '%-58s %9d ms\n' "$label" "$(for _ in 1 2 3 4 5; do once "$*"; done | sort -n | sed -n 3p)"; }
export LC_ALL=C
echo "== writing the input"
t "cp to an ordinary directory" "cp $w/big.log $p/big.log"
t "cp through the mount" "cp $w/big.log $m/in/big.log"
errors="awk '\$5 ~ /^5/' $p/big.log > $p/errors"
upper="tr a-z A-Z < $p/big.log > $p/upper"
status="awk 'NF>4 && length(\$5)>2 {c[substr(\$5,1,3)]++} END {for (k in c) print c[k], k}' $p/big.log | sort -k1,1nr -k2,2 | head > $p/status"
echo "== one 4 KiB page of a view nobody has read"
t "upper: zcfs" "dd if=$m/upper/big.log bs=4096 skip=100000 count=1 status=none"
echo "== first read"
for v in errors upper status; do eval cmd=\$$v; r=$v; [ $v = status ] && r=by_status
  t "$v: tool writes the file, then cat" "$cmd && cat $p/$v"
  t "$v: zcfs" "cat $m/$r/big.log"
  cmp "$m/$r/big.log" "$p/$v"
done
echo "== second read"
for v in errors upper status; do r=$v; [ $v = status ] && r=by_status
  t5 "$v: cat the real file" "cat $p/$v"
  t5 "$v: zcfs" "cat $m/$r/big.log"
done
echo "== 20 bytes overwritten in the middle, then read again"
for f in "$p/big.log" "$m/in/big.log"; do printf 'XXXXXXXXXXXXXXXXXXXX' | dd of="$f" bs=1 seek=500000000 conv=notrunc status=none; done
for v in errors upper status; do eval cmd=\$$v; r=$v; [ $v = status ] && r=by_status
  t "$v: tool again, then cat" "$cmd && cat $p/$v"
  t "$v: zcfs" "cat $m/$r/big.log"
  cmp "$m/$r/big.log" "$p/$v"
done
t "fingerprint: sha256sum the file" "sha256sum $p/big.log"
t "fingerprint: zcfs" "cat $m/fingerprint/big.log"
echo "== one line appended, then read again"
for f in "$p/big.log" "$m/in/big.log"; do echo '2026-01-02T00:00:00.000 10.0.0.1 GET /appended 599 1' >> "$f"; done
for v in errors status; do eval cmd=\$$v; r=$v; [ $v = status ] && r=by_status
  t "$v: tool again, then cat" "$cmd && cat $p/$v"
  t "$v: zcfs" "cat $m/$r/big.log"
  cmp "$m/$r/big.log" "$p/$v"
done
echo "== one line inserted near the start (the editor rewrites the whole file)"
{ head -n 1000 "$p/big.log"; echo '2026-01-01T00:00:00.000 10.0.0.1 GET /inserted 500 1'; tail -n +1001 "$p/big.log"; } > "$w/inserted.log"
cp "$w/inserted.log" "$p/big.log"; cp "$w/inserted.log" "$m/in/big.log"
for v in errors status; do eval cmd=\$$v; r=$v; [ $v = status ] && r=by_status
  t "$v: tool again, then cat" "$cmd && cat $p/$v"
  t "$v: zcfs" "cat $m/$r/big.log"
  cmp "$m/$r/big.log" "$p/$v"
done
echo "== one 4 KiB page from the middle of a view already read"
t5 "errors: real file" "dd if=$p/errors bs=4096 skip=2000 count=1 status=none"
t5 "errors: zcfs" "dd if=$m/errors/big.log bs=4096 skip=2000 count=1 status=none"
echo "== the price of FUSE alone"
t5 "cat the input, ordinary directory" "cat $p/big.log"
t5 "cat the input through the mount" "cat $m/in/big.log"
du -sh "$w/store/cache" | sed 's/^/cache on disk: /'
fusermount3 -u "$w/mnt"; sleep 1; cat "$w/store/last-run.txt"
