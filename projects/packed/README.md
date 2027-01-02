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

## What is in the way

- A `.zst` written by the `zstd` command is a single frame: nothing above splits it.
- btrfs keeps compressed files as independent 128 KiB pieces, but handing them to a
  program without decompressing them
  [needs CAP_SYS_ADMIN](https://lore.kernel.org/all/20191021180522.GA81648@vader/T/)
  (refused to an ordinary user, see `../known`). The assumption to change: a small privileged helper, or pieces
  cut by whoever writes the data (zcfs, bgzip, several zstd frames).
