# Linux C files in ZC

A file such as `lib/sort.c` is translated to ZC, compiled back to C by `bin/zc`, and installed in place of the original.

```sh
# in a configured kernel tree (CONFIG_TEST_SORT=y to run the kernel's own test at boot)
projects/zc_linux_sort/build.sh /path/to/linux                       # lib/sort.c
projects/zc_linux_sort/build.sh /path/to/linux /tmp/w lib/crc32.c lib/ctype.c
make -C /path/to/linux bzImage

# userspace comparison with the original: same cmp/swap calls, same bytes
projects/zc_linux_sort/test/run.sh /path/to/linux/lib/sort.c.orig
```

Limits:

- A body that follows pointers, calls outside the file or uses asm is a `raw` block, with no ZC safety guarantee. Bodies that only compute are checked: 20 of the 84 functions in the converted files. There a division by zero or an over-wide shift traps.
- The translator (`zclang/c_lift_zc64.py`) fails on what it does not handle. On a 6.14 tinyconfig it converts 27 of 132 `lib/` files (9 of them define no function in that configuration); the kernel built with all 27 boots, unpacks a gzip initramfs and runs its `init`, and its sort, list_sort, CRC, `int_pow`, `int_sqrt`, `siphash`, `div64`, bitops, rhashtable and hexdump tests pass.
- Loops are written as `for` up to `u64` max with `stop`, so their loop bound proves nothing.
- `test/stub/linux/sort.h` is copied from Linux (GPL-2.0).
