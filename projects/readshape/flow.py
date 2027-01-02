#!/usr/bin/env python3
"""flow.py [DIR]: 32 768 small files (1 GiB) made in a shuffled order under DIR (default:
here), read by std/flow by name and by place on the disk, 7 times each, nothing of them
in memory. Linux. Writes only in a folder of its own, removed at the end; no sudo."""
import os, random, shutil, statistics, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
work = tempfile.mkdtemp(prefix="flow-", dir=sys.argv[1] if len(sys.argv) > 1 else ".")
try:
    work = os.path.abspath(work)
    assert shutil.disk_usage(work).free > 3 << 30, "3 GiB free are needed"
    os.mkdir(f"{work}/data")
    rng = random.Random(3)
    block = b"".join(b'{"id":%d,"v":%d,"name":"abc"}\n' % (i, i * 7919 % 16384) for i in range(3000))
    sizes = [rng.randrange(4096, 61440) for _ in range(32768)]
    order = list(range(len(sizes)))
    rng.shuffle(order)
    for i in order:
        with open(f"{work}/data/f{i:06d}", "wb") as f:
            f.write(block[:block.rfind(b"\n", 0, sizes[i]) + 1])
    os.sync()
    subprocess.run([f"{here}/../../bin/zc", f"{here}/flow.zc", "-o", f"{work}/flow", "--opt", "O3", "--march", "native"], check=True)

    def drop():
        for e in os.scandir(f"{work}/data"):
            fd = os.open(e.path, os.O_RDONLY)
            os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
            os.close(fd)

    times, answers = {"name": [], "any": []}, set()
    for _ in range(7):
        for how in times:
            drop()
            out = subprocess.run([f"{work}/flow", how], cwd=work, capture_output=True, text=True, check=True).stdout.split()
            times[how].append(int(out[1]))
            answers.add((out[3], out[5]))
    assert len(answers) == 1, answers
    for how, t in times.items():
        print(f"{'by name' if how == 'name' else 'by place':9s} median {statistics.median(t)} ms ({min(t)}-{max(t)})")
finally:
    shutil.rmtree(work, ignore_errors=True)
