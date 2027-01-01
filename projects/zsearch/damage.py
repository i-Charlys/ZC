#!/usr/bin/env python3
"""damage.py ZSEARCH FILE.zs STRING: flip bytes of the file, or cut it, 300
times. Each search must give the right answer or refuse, never a wrong one."""

import random
import subprocess
import sys

binary, path, string = sys.argv[1:]
good = subprocess.run([binary, "find", path, string], capture_output=True).stdout
data = open(path, "rb").read()
rng, right, refused = random.Random(1), 0, 0
for i in range(300):
    bad = bytearray(data)
    if i % 10 == 9:
        del bad[rng.randrange(len(bad)):]
    else:
        # the header, the table and the checksums are small: aim there too
        span = len(bad) if i % 3 else min(len(bad), 600_000)
        for _ in range(rng.choice((1, 1, 8))):
            bad[rng.randrange(span)] ^= 1 << rng.randrange(8)
    open(path + ".bad", "wb").write(bad)
    r = subprocess.run([binary, "find", path + ".bad", string], capture_output=True)
    if r.returncode == 2:
        refused += 1
    elif r.returncode in (0, 1) and r.stdout == good:
        right += 1
    else:
        sys.exit(f"damage {i}: exit {r.returncode}, {len(r.stdout)} bytes instead of {len(good)}")
print(f"300 damaged copies: {refused} refused, {right} answered right, 0 wrong")
