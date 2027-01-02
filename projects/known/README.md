# What the file system already knows

```sh
./known.py DIR      # writes about 600 MiB in a folder of its own, then removes it
```

Run as an ordinary user on btrfs (mounted with compression), XFS and ext4, on a
virtual machine (the btrfs and XFS ones are images in a file: no real disk in the
times).

| | btrfs | XFS | ext4 |
|---|---|---|---|
| Holes: count in a 512 MiB file holding 32 MiB of data | 537 to 33 ms | 436 to 32 ms | 445 to 39 ms |
| Clone of 64 MiB proven identical from its map | 0.3 ms (bytes: 51 ms) | 0.2 ms (bytes: 45 ms) | no clones |
| Stored checksums | root only | none for data | none for data |
| Compressed bytes, as they are | root only | none | none |

**Holes** work on a file nobody ever saw: they read as zeros, so a word without a
zero byte is only in the data regions (`SEEK_DATA`). The gain is the share of holes
(virtual machine images, some database files); a file without holes gains nothing.

**Shared blocks** only say something about clones and snapshots. Two files with the
same map (`FIEMAP`), both flagged shared, same file system and size, unchanged
while asked, hold the same bytes.

Two traps, both run by the script:

- On compressed btrfs, two different pieces of one compressed extent are given the
  same address. Extents flagged encoded prove nothing, so this trick does not apply
  to compressed files.
- A map kept from earlier does not say that a file is unchanged: on XFS and ext4 a
  rewrite leaves it as it was.

## Other places that already know something (not measured here)

- **git**: `git ls-files -s` lists a hash of every tracked file as last added;
  equal hashes, equal contents. It says nothing about later edits.
- **zip**: a directory at the end lists names, sizes and a CRC-32 per file.
- **SQLite**: an indexed question reads a few pages of the tree, not the table.
- **Parquet**: a footer holds the minimum and maximum of each column per group of
  rows; groups that cannot match are skipped.
- **Disks that compute**: NVMe has had a command set for running programs on the
  drive [since January 2024](https://nvmexpress.org/?p=19435). It needs a drive
  that implements it, which we do not have.
