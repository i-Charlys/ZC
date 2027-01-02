#!/bin/sh
# petits.sh WORKDIR: where the time goes on small files that are not in memory.
# Makes 32 768 files (1 GiB) under WORKDIR/petits-data and runs chrono.c on them:
# std/flow and the ring of ring.c from the same start, the folder's listing timed
# apart, the files by name, by inode or as the folder gives them, 9 runs each, each
# in turn. Linux, 2 GiB free, a few minutes. It removes what it made. No sudo.
set -eu
here=$(cd "$(dirname "$0")" && pwd); csrc=$here/../../csrc
mkdir -p "$1/petits-data"; w=$(cd "$1/petits-data" && pwd); trap 'rm -rf "$w"' EXIT
mkdir -p "$w/data"
python3 - "$w" <<'PY'
import os, random, sys
os.chdir(sys.argv[1])
rng = random.Random(3)
block = b"".join(b'{"id":%d,"v":%d,"name":"abc"}\n' % (i, i * 7919 % 16384) for i in range(3000))
order = list(range(32768)); sizes = [rng.randrange(4096, 61440) for _ in order]
rng.shuffle(order)
for i in order:
    with open(f"data/f{i:06d}", "wb") as f: f.write(block[:block.rfind(b"\n", 0, sizes[i]) + 1])
PY
cc -O3 -march=native -pthread -include "$here/chrono.h" -c "$csrc/zc_flow.c" -o "$w/flow.o"
cc -O3 -march=native -pthread "$here/chrono.c" "$w/flow.o" -o "$w/chrono"
sync; sleep 60
cd "$w" && ./chrono
