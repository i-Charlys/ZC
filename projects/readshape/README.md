# Does the order of reading change the time?

    ./run.sh [--dir DIR] [--mb 2048] [--small-mb 1024] [--rounds 3] [--written shuffled]

It writes one large file and many small ones (3 GiB in all by default, once) in
a folder of its own under DIR, empties them from memory before every run and
says how much stayed, then removes everything. It needs a C compiler, and
python3 for the ZC column; no sudo. Linux and macOS.

Shapes: `up` in order, `1` from the middle in both directions, `64` and `256`
points growing both ways until they meet, `random`. Every shape is run with the
same numbers of requests in flight (1, 8, 32, 128 threads), so that a gain from
asking in parallel is not credited to the shape. Blocks are handled as they come
back; the lines cut at block edges are joined at the end. The reading is in C
(ZC has no way yet to start parallel reads from `par for`, E5101); the
computation is run both in C and in ZC (`kernel.zc`).

## Measured

4 cores, ext4 on a **virtual cloud disk**, which says nothing sure about a real
NVMe or a hard disk. 2 GiB file, median of 3, fastest choice of block size:

| order, requests | one file | 32 500 small files, 1 GiB |
|---|---:|---:|
| ordinary `read()`, 1 | 1065 ms | 1969 ms |
| up, 8 | 552 ms | 574 ms |
| up, best (32 or 128) | 526 ms | 370 ms |
| middle both ways, best | 530 ms | 377 ms |
| 64 points, best | 518 ms | 421 ms |
| 256 points, best | 506 ms | 422 ms |
| random, best | 514 ms | 429 ms |

Here the gain comes from the requests in flight (2 times on one file, 5 times
on small files), not from the shape: at equal parallelism the shapes are within
5 % on one file, and reading in order is best on small files. The computation
alone runs at 2.7 GB/s in C and in ZC.

## Why name order won on small files

The files were made in name order, so name order was also the order on the disk.
With `--written shuffled` (made in a random order), 32 700 files, 1 GiB:

| requests | by name | by place on the disk (`disk`, FIEMAP, no rights needed) |
|---|---:|---:|
| 8 | 655 ms | 597 ms |
| 32 | 505 ms | 445 ms |
| 128 | 448 ms | 374 ms |

What helps is the order of the blocks on the disk, not of the names: sorting by
place wins back what name order had (about 375 ms at 128 either way). Ext4 on a
virtual disk; not yet tried with this option on a real NVMe or a hard disk.

## From a ZC program: `std/flow`

Same machine, same computation (`kernel.zc`), nothing of the file in memory,
median of 7 runs, before the number of requests was fixed (see below). "ordinary"
is a plain `for` over what is handed out; "spread" has a `par reduce` inside it.

| | 2 GiB file | 32 800 files, 1 GiB |
|---|---:|---:|
| ordinary loop over `bytes_map` | 1287 ms | |
| `par reduce` over `bytes_map` | 893 ms | |
| `flow_read`, ordinary | 1009 ms | 555 ms |
| `flow_read`, spread | 631 ms | 627 ms |
| best of the C benchmark above (around memory) | 506 ms | 370 ms |

The C figures are not reached. The C benchmark computes in the thread that read
each piece; `std/flow` hands the bytes to the program's thread. With the file already in memory `par reduce` over `bytes_map` (275 ms)
stays well ahead of `std/flow` (733 ms).

### Many small files, by inode number: `flow_open_any`

For a result that does not depend on which file comes first (a sum, a count),
`flow_open_any` hands out a folder's files by inode number, which the listing
already gave. Files made in a shuffled order of their names, on XFS (an image in a
file): taken by name, the next file is further on the disk half the time, 400 MB
away on average; taken by inode, 99 % of the time, 7 MB away. On ext4: 50 % and
45 GB by name, 77 % and 540 MB by inode.

On the virtual disk used here it changes nothing (`./flow.py`, 32 768 files,
1 GiB: 581 ms by inode, 589 ms by name). Asking FIEMAP for each file's real place,
tried first, cost 45 to 57 ms at the opening and won less than that. If a real disk
shows nothing either, this function should go.

### How many requests at once

The number was searched for while reading, doubling and halving, and ended anywhere
from 2 to 64 from one run to the next. Fixed, on 32 800 small files: 4 requests
842 ms, 16 582 ms, 32 563 ms, 64 766 ms; on one 2 GiB file read from the disk: 4
656 ms, 8 692 ms, 16 767 ms, 32 881 ms. Now: 32 for a folder, 8 for one file from
the disk, 4 for one already in memory, halved only if the bytes come much slower
twice in a row. Before and after, medians of 9: small files 671 to 589 ms, the big
file 766 to 709 ms.

Handing the program the lines where they were read, without the copy into its own
buffer, was tried and removed: 538 ms against 537. The bytes have to go from the
core that read them to the core that computes, copied or not.

### The same loop, run by the threads that read

The compiler now takes a `flow_read` loop that only adds up and runs its body in
the readers (`docs/syntax.md`, warning `W5002` when it cannot). The program does
not change. A loop counting newlines with a function and one byte value element by
element, medians of 7 to 9:

| | as written | moved |
|---|---:|---:|
| 2 GiB file, from the disk | 1899 ms | 601 ms |
| 2 GiB file, already in memory | 1874 ms | 531 ms |
| 32 768 files, 1 GiB | 1282 ms | 587 ms |

The gain is the computation now running on several cores; where the loop computes
little, reading is the limit and moving it wins little (summing `"v"` over the
small files, tried in C: 581 against 578 ms).

## A question on the fly: `./ring.sh WORKDIR`

Nothing kept: threads read into buffers they reuse, compute each piece as soon as
it arrives, in any order, and only the lines cut at the edges are joined at the
end (`ring.c`). 2 GiB of lines, same virtual disk, 4 cores, medians of 5:

| from the disk | time | memory |
|---|---:|---:|
| the disk alone, nothing computed | 496 ms | 20 MiB |
| ring, 16 x 1 MiB, around memory | 504 ms | 20 MiB |
| ring, 16 x 256 KiB, around memory | 567 ms | 14 MiB |
| `std/flow`, a loop that adds up (`ring.zc`) | 498 ms | 34 MiB |
| `mmap`, 4 threads | 894 ms | the whole file |

| file already in memory | time | memory |
|---|---:|---:|
| ring, 4 x 256 KiB, through memory | 138 ms | 12 MiB |
| `std/flow` | 175 ms | 34 MiB |
| `mmap`, 4 threads | 295 ms | the whole file |
| ring around memory (`O_DIRECT`): the wrong way then | 578 ms | 15 MiB |

- With a few reused buffers the question goes at the disk's speed.
- A file in memory wants no `mmap`: copying into a small buffer that stays in the
  cache beats mapping its pages. It only must not be read around memory, so a
  look at which pages are there chooses.
- "Is it there?" stops at the first piece that has it: 1 ms and 1 MB read when it
  is at the start, the whole file when it is absent.
- 32 768 small files (1 GiB) from the disk: ring 64 x 64 KiB 443 ms, `std/flow`
  516 ms.

When its readers also compute, `std/flow` now brings 512 KiB pieces instead of
2 MiB: 597 to 498 ms from the disk, 306 to 175 ms from memory, 130 to 34 MiB.
A virtual disk says nothing sure about a real NVMe.
