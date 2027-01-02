#!/bin/sh
# petits.sh WORKDIR: where the time goes on small files that are not in memory.
# Makes 32 768 files (1 GiB) under WORKDIR/petits-data and runs chrono.c on them:
# std/flow (a group's files one by one, against a group a reader and one file a
# unit) and the ring of ring.c from the same start, the folder's listing timed
# apart, 9 runs each, each in turn. Linux, 2 GiB free, a few minutes. It removes what it made. No sudo.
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
flow() { # object, prefix of its names, what is set differently
    o=$1; p=$2; shift 2
    cc -O3 -march=native -pthread -include "$here/chrono.h" -Dzc_flow_open=${p}open -Dzc_flow_sum=${p}sum \
        -Dzc_flow_requests=${p}requests -Dzc_flow_close=${p}close -Dzc_flow_read=${p}read -Dzc_flow_ok=${p}ok \
        "$@" -c "$csrc/zc_flow.c" -o "$w/$o"
}
flow flow.o zc_flow_
flow groups.o groups_ -DSPLIT=0
flow files.o files_ -DSPLIT=0 -DGROUP=1u -DAHEAD=256u
cc -O3 -march=native -pthread "$here/chrono.c" "$w/flow.o" "$w/groups.o" "$w/files.o" -o "$w/chrono"
sync; sleep 60
cd "$w" && ./chrono
