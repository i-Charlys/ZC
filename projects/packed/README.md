# Counting in compressed data

```sh
cc -O3 -march=native packed.c -o packed -lz -lzstd -llz4 -lpthread
./packed --check && ./packed
```

All figures: a 4-core x86 virtual machine, generated log lines, files already in
memory (no disk in the times).

## Searching the compressed form: how much there is to win

One stream, one thread, 256 MiB, medians of 5, two runs:

| | ratio | decompress | search | search, share of both |
|---|---:|---:|---:|---:|
| gzip -6 | 6.4 | 454-500 ms | 17-21 ms | 4 % |
| zstd -3 | 6.1 | 132-143 ms | 17-21 ms | 11-13 % |
| lz4 | 3.8 | 55-57 ms | 17-21 ms | 23-28 % |

Not built. A method that searches these formats without decompressing still has to
decode their codes one after another, so what it can save is the search above and
the copying of repeats (not measured apart).

## Data cut in independent pieces

The same 256 MiB in 128 KiB zstd frames: 156 ms on one thread, 40 ms on four, same
ratio (6.1). Occurrences that straddle a cut are counted from 63 bytes kept on each
side of it; `--check` compares 3000 random cuts with a plain search.

"Each piece once" (identical compressed pieces are decompressed a single time): on
the same 64 MiB four times, 31-39 ms against 40; on data with no repeat, 59-62
against 40. It only sees copies that start on a piece boundary. Not worth doing by
default.

## An ordinary `.gz` that nobody cut

1 GiB of lines, `gzip -6`, then counting them with `grep -F -c` (medians of 5):

| | time |
|---|---:|
| `gzip -dc \| grep` | 4.31 s |
| `rapidgzip -P 1 -d -c \| grep` | 1.71 s |
| `rapidgzip -P 2 -d -c \| grep` | 0.94 s |
| `rapidgzip -P 4 -d -c \| grep` | 0.69 s |
| `grep` on the uncompressed file | 0.41 s |

[rapidgzip](https://pypi.org/project/rapidgzip/) 0.17.0 (`pip install rapidgzip`,
not ours) starts at several places in the middle of the stream, guesses where a
block begins, decodes without the 32 KiB that came before and fills those holes in
afterwards. Part of the gain over `gzip` is a better decoder (zlib alone, one core:
1.78 s to decompress only), the rest is the cores.

## From the disk: `disk.c`

```sh
cc -O3 -march=native -pthread disk.c -o disk -lzstd -llz4 && ./disk FILE_OF_LINES
```

The compressed bytes go from the disk to memory, and each thread unfolds one
frame into a buffer it reuses and counts in it. 2 GiB of generated lines, 1 MiB
frames, 16 threads, 4 cores, **virtual disk** (about 4.3 GB/s), medians of 5:

| kept as | ratio | from the disk | unfolds, one core |
|---|---:|---:|---:|
| itself | 1 | 533 ms | |
| lz4 | 3.7 | 314 ms | 4.1 GB/s |
| zstd -3 | 6.7 | 416 ms | 2.3 GB/s |
| zstd -1 | 6.7 | 442 ms | 2.1 GB/s |

The time is close to the larger of two: the compressed bytes at the disk's speed,
or the bytes at the speed all the cores unfold and count them. So a compressed
file wins while the disk is slower than the cores: here, about 8 GB/s with lz4
and 5.5 GB/s with zstd on 4 cores, and twice that on 8. Above, the plain file
wins. These lines compress well; real data often less. It applies to files
already compressed in pieces: nothing here asks to compress one first.

## What is in the way

- A `.zst` written by the `zstd` command is a single frame: nothing above splits it.
- btrfs keeps compressed files as independent 128 KiB pieces, but handing them to a
  program without decompressing them
  [needs CAP_SYS_ADMIN](https://lore.kernel.org/all/20191021180522.GA81648@vader/T/)
  (refused to an ordinary user, see `../known`). The assumption to change: a small privileged helper, or pieces
  cut by whoever writes the data (zcfs, bgzip, several zstd frames).
