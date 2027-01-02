#!/bin/sh
# ring.sh WORKDIR: makes a 2 GiB file of lines and 32 768 small files (1 GiB) under
# WORKDIR/ring-data, then runs ring.c and std/flow on them. Linux, 4 GiB free.
# It removes what it made. No sudo.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
w=$1/ring-data; mkdir -p "$w/data"; trap 'rm -rf "$w"' EXIT
python3 - "$w" <<'PY'
import os, random, sys
os.chdir(sys.argv[1])
rng = random.Random(3)
block = b"".join(b'{"id":%d,"v":%d,"name":"abc"}\n' % (i, i * 7919 % 16384) for i in range(3000))
with open("big.json", "wb") as f:
    while f.tell() < 2 << 30: f.write(block)
order = list(range(32768)); sizes = [rng.randrange(4096, 61440) for _ in order]
rng.shuffle(order)
for i in order:
    with open(f"data/f{i:06d}", "wb") as f: f.write(block[:block.rfind(b"\n", 0, sizes[i]) + 1])
PY
cc -O3 -march=native -pthread "$here/ring.c" -o "$w/ring"
"$here/../../bin/zc" "$here/ring.zc" -o "$w/flow" --opt O3 --march native
sync
cd "$w" && ./ring big.json data ./flow
