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
median of 7 runs. "ordinary" is a plain `for` over what is handed out; "spread"
has a `par reduce` inside it.

| | 2 GiB file | 32 800 files, 1 GiB |
|---|---:|---:|
| ordinary loop over `bytes_map` | 1287 ms | |
| `par reduce` over `bytes_map` | 893 ms | |
| `flow_read`, ordinary | 1009 ms | 555 ms |
| `flow_read`, spread | 631 ms | 627 ms |
| best of the C benchmark above (around memory) | 506 ms | 370 ms |

The C figures are not reached. The bytes are copied once more into the
program's buffer, and that copy and the computation follow each other on one
thread. With the file already in memory `par reduce` over `bytes_map` (275 ms)
stays well ahead of `std/flow` (733 ms).
