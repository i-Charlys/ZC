# Does the order of reading change the time?

    ./run.sh [--dir DIR] [--mb 2048] [--small-mb 1024] [--rounds 3]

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
