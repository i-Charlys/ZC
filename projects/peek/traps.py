#!/usr/bin/env python3
"""Files on which an answer that does not read everything is wrong while nothing it
checks looks wrong. Python's json is the judge; `parse` must agree with it."""
import json, os, random, subprocess, sys, tempfile

peek = os.path.abspath(sys.argv[1])
rng = random.Random(1)
def row(i, age): return '{"id":%d,"age":%d,"name":"abc"}' % (i, age)
usual = [row(i, rng.randrange(100)) for i in range(2000)]
TRAPS = {
    "none (the usual file)": [],
    "a line shorter than any seen": ['{"id":1,"age":5}', row(2, 99)],
    "age written before the id": ['{"age":99,"id":7,"name":"abc"}'],
    "an age inside an inner object": ['{"id":1,"x":{"age":99},"age":5,"name":"abc"}'],
    "the key written twice": ['{"id":1,"age":99,"age":5,"name":"abc"}'],
    "two mistakes that cancel": ['{"id":1,"age":5}', row(2, 99), '{"id":3,"age":99,"age":5,"name":"abc"}'],
}
with tempfile.TemporaryDirectory() as d:
    os.chdir(d)
    print(f"{'trap':34s} {'truth':>6s} {'parse':>6s} {'scan':>6s} {'peek':>6s}")
    for name, odd in TRAPS.items():
        rows = usual[:1000] + odd + usual[1000:]
        open("data.json", "w").write("".join(r + "\n" for r in rows))
        truth = sum(json.loads(r).get("age", 0) > 30 for r in rows)
        got = {}
        for mode in ("j", "s", "p"):
            out = subprocess.run([peek, mode], capture_output=True, text=True, check=True).stdout
            got[mode] = int(out.split()[1])
        assert got["j"] == truth, (name, got, truth)
        print(f"{name:34s} {truth:6d} {got['j']:6d} {got['s']:6d} {got['p']:6d}")
