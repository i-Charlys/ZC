# Seeing through: a question on a file, looking only at what decides

"How many lines have `age` above 30?" on a JSON file, one object per line, never
seen before. `peek.zc` learns from the first 64 lines how much stands before
`"age":` and after its value, jumps there, looks at the number (its length, then
its first digits), jumps over the rest and finds the end of the line. On lines
longer than pages it does not load what it jumps over, and asks for the pages of
the next 64 lines ahead.

Two types: `Probable` (rests on that learnt shape) and `Exact` (every byte parsed
as JSON, or a promise by the writer that rows have a fixed width). Passing one
for the other does not compile.

    ../../bin/zc main.zc -o peek --opt O3 --march native
    cc -O3 gen.c -o gen && ./gen long 1073741824 > data.json && ./peek p
    ./traps.py ./peek
    # base.cpp: the C and simdjson readers (simdjson 3.12.2 single header, not kept here)

## Measured

1 GiB files, 4 cores, ext4 on a virtual disk, median of 3, one thread. "cold"
means nothing of the file in memory.

| | cold | warm | bytes looked at | loaded from disk |
|---|---:|---:|---:|---:|
| **lines of 60 KB** | | | | |
| see-through (Probable) | 102 ms | 21 ms | 0.2 % | 212 MiB |
| every byte, C | 464 ms | 122 ms | 100 % | 1 GiB |
| simdjson | 492 ms | 432 ms | 100 % | 1 GiB |
| every byte as JSON, ZC (Exact) | 872 ms | 828 ms | 100 % | 1 GiB |
| **lines of 38 B** | | | | |
| see-through (Probable) | 775 ms | 730 ms | 41 % | 1 GiB |
| every byte, C | 553 ms | 556 ms | 100 % | 1 GiB |
| simdjson | 1021 ms | 963 ms | 100 % | 1 GiB |
| every byte as JSON, ZC (Exact) | 2358 ms | 2233 ms | 100 % | 1 GiB |
| **rows of 40 B, width promised** | | | | |
| `fixed` (Exact) | 508 ms | 264 ms | 7.5 % | 1 GiB |
| every byte, C | 502 ms | 603 ms | 100 % | 1 GiB |

The disk hands out whole pages (4 KiB): with short lines every page holds
hundreds of values, so jumping saves nothing there, whatever the processor looks at.

## When it is wrong

`traps.py` (2 000 lines, a few odd ones in the middle). The chaining of lines
never notices any of these.

| added to the file | truth | every byte, assumed shape | see-through |
|---|---:|---:|---:|
| a line shorter than any seen | 1411 | 1411 | 1410 |
| `age` written before `id` | 1411 | 1411 | 1410 |
| an `age` inside an inner object | 1410 | 1411 | 1411 |
| the key written twice | 1410 | 1411 | 1411 |
| two mistakes that cancel | 1411 | 1412 | 1411, right by luck |

Reading a random 1 % of the lines in full would show a shape that is often
broken, and would miss a single odd line 99 times in 100. What would make the
see-through answer exact is something this file does not carry: a promise about
its shape from whoever wrote it, kept true by a check of the file's identity.

## A count that gets sharper (`estimate.zc`)

Pieces of 64 KiB drawn at random, each once, until the 95 % margin is within 1 %
and at least 200 pieces had something to count; reading on gives the full count
(the same as a scan, with the same assumption on the shape). The piece is the
unit, so long lines are not favoured and neighbouring lines are not taken as
independent. The result is an `Approx`, a third type. Pieces are asked for 32
ahead.

    ../../bin/zc est_main.zc -o est --opt O3 --march native

1 GiB, nothing in memory, one thread:

| file | pieces read to stop | time | full pass in C | margin held, 200 draws |
|---|---:|---:|---:|---:|
| ages at random | 1 % | 0.03 s | 0.55 s | 192 |
| lines of 60 KB | 53 % | 0.65 s | 0.48 s | 191 |
| sorted by age | 51 % | 0.8 s | 0.55 s | 189 |
| matches in one stretch of 1 % | 100 % | 1.4 s | 0.55 s | 200 (exact) |

Only the first case gains. When pieces differ a lot from each other, reading at
random is slower than reading straight through. The rule of 200 pieces was added
after the last file: before it, a draw that saw no match answered "0, margin 0".
It is a guard, not a proof: a rarer oddity than the draw can see stays unseen.
Approximate queries with error bounds are long known in databases (online
aggregation, `TABLESAMPLE`, BlinkDB); the part that is ZC here is that the type
cannot be mistaken for a count.
