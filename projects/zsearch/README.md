# zsearch: search a frozen tree, opening only what can hold the answer

```bash
cc -O3 -march=native -o zsearch zsearch.c -lzstd -pthread
./zsearch pack linux linux.zs
./zsearch find linux.zs kmalloc_array
```

The text is cut at line ends into 21 547 parts of about 64 KiB, each compressed
with zstd. Each part marks its three-byte groups in 65 536 bits, and the marks
are stored sideways: a search ANDs one row per group of its string and opens only
the parts left. A part can be opened for nothing; no match is missed.

## Measured

Linux 6.8 source (Ubuntu package), 1.8 GB, of which 1.4 GB of text in 83 578
files. Cloud VM, 4 cores, ms, median of five (`bench.sh`). "Cold" drops the
kernel's page cache; the virtual disk may keep its own.

| string | lines | ripgrep | csearch | zsearch |
| :-- | --: | --: | --: | --: |
| **warm** | | | | |
| `ext4_mb_new_blocks` | 19 | 151 | 4 | 2 |
| `zzqqxxjj` (absent) | 0 | 156 | 1 | 1 |
| `copy_from_user(` | 3396 | 156 | 122 | 31 |
| `static int __init` | 8516 | 161 | 420 | 92 |
| `if` | 2339920 | 305 | 3492 | 581 |
| **cold** | | | | |
| `ext4_mb_new_blocks` | 19 | 2017 | 13 | 7 |
| `zzqqxxjj` (absent) | 0 | 1979 | 5 | 5 |
| `copy_from_user(` | 3396 | 1927 | 259 | 88 |
| `static int __init` | 8516 | 1963 | 923 | 157 |
| `if` | 2339920 | 2045 | 7480 | 629 |

| | size | built in |
| :-- | --: | --: |
| `linux.zs` (holds its own text) | 419 MB | 18 s |
| Code Search index, plus the 1.8 GB tree | 157 MB | 8 s |
| the tree as a `tar.zst` (no index, 1.65 s to search) | 348 MB | |

## Limits

- One literal string in one line. No regular expression, no case folding.
- Under three bytes every part is opened: ripgrep on the plain tree is then
  faster when everything is in memory.
- The file is a frozen copy. Change the tree and it still answers about the old
  one until you pack it again.
- Only text files (no zero byte). Hidden files are included, symlinks are not
  followed.
- Damage is detected (checksums on the table, each row used and each part
  opened); forgery is not. fs-verity would fix the file against changes, but
  this kernel is built without it, so it is untested.

`check.sh` compares answers with GNU grep; `damage.py` flips bytes and cuts the
file 300 times and requires the right answer or a refusal.
