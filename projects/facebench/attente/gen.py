#!/usr/bin/env python3
"""Writes the data of the third series into the directory given, with a fixed seed."""
import random, sys
from pathlib import Path

d = Path(sys.argv[1]).resolve()
(d / "petits").mkdir(parents=True, exist_ok=True)
(d / "gros").mkdir(exist_ok=True)
rng = random.Random(7)
words = ["".join(rng.choice("abcdefghijklmnopqrstuvwxyz") for _ in range(rng.randint(2, 9)))
         for _ in range(4000)]


def text(size):
    lines, n = [], 0
    while n < size:
        line = " ".join(rng.choice(words) for _ in range(rng.randint(4, 14)))
        lines.append(line)
        n += len(line) + 1
    return "\n".join(lines) + "\n"


names = []
for i in range(2000):
    p = d / "petits" / f"f{i:04}.txt"
    p.write_text(text(rng.randint(1000, 8000)))
    names.append(str(p))
(d / "petits.list").write_text("\n".join(names) + "\n")

block = text(1 << 20).splitlines()
names = []
for i in range(16):
    p = d / "gros" / f"g{i:02}.txt"
    lines = [block[rng.randrange(len(block))] for _ in range(4 * len(block))]
    for k in rng.sample(range(len(lines)), 5):
        lines[k] += " aiguille"
    p.write_text("\n".join(lines) + "\n")
    names.append(str(p))
(d / "gros.list").write_text("\n".join(names) + "\n")

with open(d / "table.csv", "w") as f:
    for i in range(200000):
        f.write(f"{i},c{rng.randrange(64):02},{rng.randrange(100000)}\n")

keys = rng.sample(range(10**7), 100000)
(d / "cles.txt").write_text("".join(f"{k} {rng.randrange(10**9)}\n" for k in keys))
(d / "questions.txt").write_text("".join(
    f"{rng.choice(keys) if rng.random() < 0.9 else rng.randrange(10**7)}\n" for _ in range(20000)))
