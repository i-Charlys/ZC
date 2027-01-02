# zcfs: a file is a rule over another file

```bash
sudo apt install fuse3 libssl-dev      # no root needed to mount
mkdir -p /tmp/mnt
projects/zcfs/zcfs.py projects/zcfs/rules.zc /tmp/store /tmp/mnt &
cp access.log /tmp/mnt/in/
cat /tmp/mnt/errors/access.log       # computed when read
cat /tmp/mnt/by_status/access.log    # computed when read
fusermount3 -u /tmp/mnt
```

`rules.zc` holds the rules; the signature of each says what it does (filter,
count by key, rewrite, byte by byte). They must be `#[caps()]` and `#[deterministic]`.

An input is cut into blocks of whole lines at places chosen by the content. Each
answer is kept under the block's SHA-256 and the hash of the compiled rules, so
a changed input redoes only the changed blocks and a changed rule redoes all.

The daemon is ZC too (`engine.zc`): it speaks the FUSE kernel protocol on
`/dev/fuse`, and `zcfs.py` builds it with the rules into one program, so there is
no callback and no C file of its own. The mount is made by `fusermount3`, which
hands the descriptor back over a socket, and `zcfs.py` unmounts if the program
is stopped or dies. It calls Linux and OpenSSL's SHA-256. All
its state lives in one reserved range of virtual memory (`std/span`) cut into
fixed regions: nothing is allocated, moved or rehashed.

## Measured

1 GiB log, 14 M lines, cloud VM with 4 cores, everything already in the page
cache, `./bench.sh /tmp/zcfs-bench`. zcfs computes with up to 4 processes; awk,
grep and tr use one, so the first read is not a comparison of equals.

| | tool writes a file | zcfs |
| :-- | --: | --: |
| copying the input in (with the search marks, below) | 237 ms | 3400 ms |
| errors (filter), first read | 1859 ms | 95 ms |
| errors, after 20 bytes changed | 1856 ms | 91 ms |
| count by status, first read | 2370 ms | 80 ms |
| count by status, after 20 bytes changed | 2396 ms | 26 ms |
| fingerprint of the file after the change (`sha256sum`) | 695 ms | 3 ms |
| capitals (a byte rule), one page never read | 818 ms | 3 ms |
| capitals, the whole of it | 818 ms | 520 ms |
| reading again an unchanged result | 2 to 116 ms | 2 to 115 ms |
| reading the input itself (FUSE alone) | 109 ms | 510 ms |

The work does not vanish: it is done while the file is written, which is why the
copy takes about 3 s longer and the first read is short. The cache held 179 MB.

Three things make limits of the first version useful:

- **Same input, same pages.** Linux keeps a view's pages in its own cache, so
  reading it again does not go through zcfs.
- **Byte rules** (`fn(u8) -> u8`) keep the size, so nothing is computed until a
  page is asked for, and nothing is stored.
- **Answers during the write.** Every 8 MiB appended, and at close, the rules
  whose answers stay under a quarter of their input run on what arrived, in a
  process of their own while the writing goes on.

## Fingerprint

`fingerprint/NAME` is a number made from the blocks' numbers without reading
them (`print_of` in `engine.zc`): the same bytes give the same number however they were cut.
Its secret stays in the store, so two stores give different numbers. It tells
contents apart by accident, not against someone who has seen fingerprints; the
cache is named by SHA-256, not by it.

## Search

`find/TEXT/NAME` prints what `grep -abF TEXT NAME` prints (`%2F` stands for `/`):

```bash
cat "/tmp/mnt/find/copy_from_user(/tree.c"
```

When a block is cut, 32768 bits record which runs of three bytes it holds. A
search reads only the blocks that have all the runs of the text, and the marks
follow every change. A block ends with a line, so no text straddles two.

1.27 GB of Linux 6.8 C sources in one file (`grep -abF` → zcfs, first time):

| text | lines | grep | zcfs |
| :-- | --: | --: | --: |
| `ext4_mb_new_blocks` | 19 | 422 ms | 4 ms |
| absent | 0 | 169 ms | 3 ms |
| `copy_from_user(` | 3370 | 358 ms | 29 ms |
| `static int __init` | 8493 | 396 ms | 122 ms |

On the 1 GiB log, whose random paths hold nearly every run of letters, fewer
blocks are ruled out: 76 to 406 ms against 400 to 1032 ms for grep. Asking again
without a change takes 2 to 13 ms.

The price: writing takes about 1 s more per GiB (copy of the log 2.4 → 3.4 s),
and the marks take 4 KiB of RAM a block, 7 to 9 % of the text.

## JSON

`json/QUESTION/NAME` answers a question about `in/NAME`, a file of one object
per line or one array of objects: `sum:FIELD` (sum and number of the integers),
`count:FIELD=VALUE`, `rows:FIELD=VALUE` (`offset:record`). VALUE is written as
JSON (`"abc"`, `12`, `null`). The fields are kept as columns under each block's
SHA-256, made in the background while the file is written; `queries.log` gives,
for every question, the bytes of the file it had to read. When columns cannot be
made (records running across blocks for more than 32 MiB, which indented JSON
made of the same few lines can do, or more than 64 fields), the question is
answered by one pass over the file: slower, never refused. Only a single record
of 96 MiB or more is.

1 GiB, 28 million lines `{"id":…,"v":…,"name":"abc"}`, 4 cores, file and cache
in memory, one run each:

| | time | bytes of the file read |
|---|---:|---:|
| full pass in C, one thread | 500 ms | 1 GiB |
| full pass in ZC, one thread | 880 ms | 1 GiB |
| first question, asked right after the copy | 270 ms | 0 |
| first question, columns already made | 170 ms | 0 |
| the same question again | under 1 ms | 0 |
| after one digit changed, or a line appended | 260 to 300 ms | 0 |
| `rows:id=…`, one record | 170 ms | 20 KB |

The price is paid while writing: 3.5 to 3.7 s through the mount against 0.25 to
0.6 s for a plain copy, and 400 MB of columns for this file. The columns are made
8 MiB at a time, by a process that reads each block once for all the rules, and a
question asked the instant the copy ends waits for the last of them only. Of the
write time, about 0.8 s is FUSE itself. The rest is the daemon's one thread and
the processes making columns sharing the four cores: a copy with no fingerprints
and no marks at all took as long, so they were not spread over more threads. The
bytes are still read once, from memory, by the process that makes the columns. A file that
arrives behind the mount's back is read when first asked. `./check_json.py`
compares every answer with a full pass while it changes the files.

## A full disk, a power cut

Columns are kept beside the bytes, not instead of them. Once the disk is 80 %
full they are no longer made, and questions are answered from the bytes. An
answer that could not be written whole is not kept. A power cut in the middle
loses nothing of the files; the cache, whose pieces are not forced to the disk
one by one, is emptied at the next mount.

Columns made later were tried (1 GiB, 4 cores): the copy takes 0.8 s with
nothing done during it, 3.0 s with the fingerprints only, against 3.65 s now; the
question asked right after it then takes 4.9 s or 2.8 s instead of 0.25 s. The
work only moves, and cores that were idle during the copy are lost.

## Limits

- A file changed in the store, not through the mount, is computed in full at the
  first `stat` or read of a view: `stat` needs the size.
- Those rules run on everything written, read or not.
- Write through `in/`. A change made straight in `store/in` is noticed by the
  file's size and dates, which is not a proof.
- A rule that traps (overflow, index out of range) ends the mount.
- One request at a time. Linux only.
- 8 rules, 256 file names, about 2 GiB a file; a line over 32 MiB is cut.
- Search: one text at a time on one thread, no regular expression, 256 texts
  remembered; past 262144 blocks (about 17 GiB in all) blocks are no longer marked
  and are always read.
- The block hashes are made on one thread: ZC refuses C calls in `par for`.
- Only the user who mounted it can reach the files; the cache is `0700`.
- `ZCFS_CACHE_MB` bounds the cache (default 4096); what goes first is not chosen
  by age.

`./check.py` mounts it, changes a log 120 times in every way (overwrite, insert,
delete, append, truncate, rename, behind its back) and compares every view, byte
for byte, with a full pass, and every search with `grep -abF`.
