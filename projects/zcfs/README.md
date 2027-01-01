# zcfs: a file is a rule over another file

```bash
sudo apt install libfuse3-dev fuse3 libssl-dev
mkdir -p /tmp/mnt
projects/zcfs/zcfs.py projects/zcfs/rules.zc /tmp/store /tmp/mnt &
cp access.log /tmp/mnt/in/
cat /tmp/mnt/errors/access.log       # computed when read
cat /tmp/mnt/by_status/access.log    # computed when read
fusermount3 -u /tmp/mnt
```

`rules.zc` holds the rules; the signature of each says what it does (filter,
count by key, rewrite). They must be `#[caps()]` and `#[deterministic]`.

An input is cut into blocks of whole lines at places chosen by the content. Each
answer is kept under the block's SHA-256 and the hash of the compiled rules, so
a changed input redoes only the changed blocks and a changed rule redoes all.

## Measured

1 GiB log, 14 M lines, cloud VM with 4 cores, everything already in the page
cache, `./bench.sh /tmp/zcfs-bench`. zcfs computes with 4 threads; awk, grep and
tr use one, so the first read is not a comparison of equals.

| | tool writes a file | zcfs |
| :-- | --: | --: |
| errors (filter), first read | 1860 ms | 1489 ms |
| errors, after 20 bytes changed | 1884 ms | 114 ms |
| count by status, first read | 2373 ms | 685 ms |
| count by status, after 20 bytes changed | 2374 ms | 15 ms |
| capitals (output as big as input), first read | 1285 ms | 1204 ms |
| capitals, after 20 bytes changed | 1258 ms | 706 ms |
| errors, after the file was rewritten with one line more | 1858 ms | 933 ms |
| one 4 KiB page of a view already read | 2 ms | 2 ms |
| reading again an unchanged result | 5 to 118 ms | 2 to 661 ms |
| reading the input itself (FUSE alone) | 110 ms | 604 ms |

The cache held 1.3 GB, most of it the capitals copy.

## Limits

- The first `stat` or read of a view computes all of it: `stat` needs the size.
- Write through `in/`. A change made straight in `store/in` is noticed by the
  file's size and dates, which is not a proof.
- A rule that traps (overflow, index out of range) ends the mount.
- One request at a time. Linux only.
- Only the user who mounted it can reach the files; the cache is `0700`.
- `ZCFS_CACHE_MB` bounds the cache (default 4096); the oldest answers go first.

`./check.py` mounts it, changes a log 120 times in every way (overwrite, insert,
delete, append, truncate, rename, behind its back) and compares every view, byte
for byte, with a full pass.
