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

## Nothing prepared, unless asked

Writing a file only stores it: a question does its work when it is asked, and a
view's answer lasts until the file changes. `ZCFS_AHEAD=1` prepares answers
while files are written (marks, fingerprints, rules, JSON columns) and keeps
them beside the bytes.

## Measured

The times of this section are with `ZCFS_AHEAD=1`.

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

The price: with `ZCFS_AHEAD=1` writing takes about 1 s more per GiB (copy of the
log 2.4 → 3.4 s), else the first search cuts and marks the file. The marks take
4 KiB of RAM a block, 7 to 9 % of the text.

## JSON

`json/QUESTION/NAME` answers a question about `in/NAME`, a file of one object
per line or one array of objects: `sum:FIELD` (sum and number of the integers),
`count:FIELD=VALUE`, `rows:FIELD=VALUE` (`offset:record`). VALUE is written as
JSON (`"abc"`, `12`, `null`). `queries.log` gives, for every question, the bytes
of the file it had to read.

By default the answer is one pass over the file as it is, nothing cut, hashed or
kept for it. A sum or a count is shared between 4 processes, each starting where
a record seems to begin; their results are added only when each stopped exactly
where the next had started, else one pass does it again. `rows` runs on one.

With `ZCFS_AHEAD=1` the fields are kept as columns under each block's SHA-256,
made while the file is written. When columns cannot be made (records running
across blocks for more than 32 MiB, which indented JSON made of the same few
lines can do, or more than 64 fields), the bytes answer. Only a single record of
96 MiB or more is refused.

1 GiB, 28 million lines `{"id":…,"v":…,"name":"abc"}`, 4 cores, file and cache
in memory, medians of 5:

| | default | `ZCFS_AHEAD=1` |
|---|---:|---:|
| copy into `in/` (plain copy: 250 to 600 ms) | 850 ms | 3.8 s |
| a question right after the copy | 600 ms | 250 ms |
| another question later | 610 ms | 180 ms |
| the same question again | under 1 ms | under 1 ms |
| kept beside the file | the answers | 400 MB of columns |

Preparing costs 2.9 s more at the copy and saves about 0.4 s a question, so it
pays from about 7 different questions on the same 1 GiB before it changes. With
the file read from the disk instead of memory the default reads all of it each
time and columns 400 MB; that was not measured.

Columns made later were also tried: in the background after the file is closed,
or at the first question. The copy is then fast but the question right after it
waits 2.8 to 6 s for them. A copy with no fingerprints and no marks at all took
as long as with them, so they were not spread over more threads.

`./check_json.py` compares every answer with a full pass while it changes the
files, and does it in both modes, as `./check.py` does.

## A full disk, a power cut

Columns are kept beside the bytes, not instead of them. Once the disk is 80 %
full they are no longer made, and questions are answered from the bytes. An
answer that could not be written whole is not kept. A power cut in the middle
loses nothing of the files; the cache, whose pieces are not forced to the disk
one by one, is emptied at the next mount.

## Limits

- A file changed in the store, not through the mount, is computed in full at the
  first `stat` or read of a view: `stat` needs the size.
- With `ZCFS_AHEAD=1`, those rules run on everything written, read or not.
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
