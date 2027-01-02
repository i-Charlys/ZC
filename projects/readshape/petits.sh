#!/bin/sh
# petits.sh WORKDIR: what holds std/flow back on small files that are not in memory?
# Makes 32 768 files (1 GiB) under WORKDIR/petits-data, builds ring.zc with std/flow as
# it is and with one thing changed at a time, and times each from the disk, the builds
# taking turns, 9 runs each, with the time on the cores. Linux, 2 GiB free. It removes
# what it made. No sudo.
set -eu
here=$(cd "$(dirname "$0")" && pwd); root=$here/../..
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
build() { # name, sed script over zc_flow.c
    rm -rf "$w/zc"; mkdir -p "$w/zc/projects"
    cp -r "$root/bin" "$root/zclang" "$root/csrc" "$root/stdlib" "$root/python" "$w/zc/"
    cp -r "$here" "$w/zc/projects/readshape"
    sed -i "$2" "$w/zc/csrc/zc_flow.c"
    "$w/zc/bin/zc" "$w/zc/projects/readshape/ring.zc" -o "$w/$1" --opt O3 --march native >/dev/null
}
around='s/w->direct = absent(w);/w->direct = !w->folder \&\& absent(w);/' # folders through memory again
alone='s/^#define GROUP .*/#define GROUP 1u/; s/return w->target > AHEAD \/ 2 ? 2 \* w->target : AHEAD;/return w ? SLOTS : 0;/'
build as_it_is ''
build through_memory "$around"
build one_file_each "$alone"
build both "$around; $alone"
build readers_64 's/^#define READERS 32u/#define READERS 64u/'
sync; sleep 60
cd "$w" && python3 - <<'PY'
import os, resource, subprocess, sys, time
names = ["as_it_is", "through_memory", "one_file_each", "both", "readers_64"]
took, cores, said = {n: [] for n in names}, {n: [] for n in names}, set()
for turn in range(9):
    for n in names:
        for f in os.listdir("data"):
            fd = os.open("data/" + f, os.O_RDONLY)
            os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
            os.close(fd)
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.monotonic()
        ran = subprocess.run(["./" + n, "folder"], capture_output=True, check=True)
        took[n].append((time.monotonic() - start) * 1000)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        cores[n].append((after.ru_utime - before.ru_utime + after.ru_stime - before.ru_stime) * 1000)
        said.add(ran.stdout)
assert len(said) == 1, said
size = sum(os.path.getsize("data/" + f) for f in os.listdir("data"))
print("cpus", len(os.sched_getaffinity(0)))
for n in names:
    t, c = sorted(took[n]), sorted(cores[n])
    print(f"{n:16} {t[4]:6.0f} ms ({t[0]:.0f}-{t[-1]:.0f})  {size / t[4] / 1e6:5.2f} GB/s  on the cores {c[4]:6.0f} ms")
PY
