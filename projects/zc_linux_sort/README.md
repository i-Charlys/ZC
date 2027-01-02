# Linux C files in ZC

A file such as `lib/sort.c` is translated to ZC, compiled back to C by `bin/zc`, and installed in place of the original.

```sh
# in a configured kernel tree (CONFIG_TEST_SORT=y to run the kernel's own test at boot)
projects/zc_linux_sort/build.sh /path/to/linux                       # lib/sort.c
projects/zc_linux_sort/build.sh /path/to/linux /tmp/w lib/crc32.c lib/ctype.c
make -C /path/to/linux bzImage

# userspace comparison with the original: same cmp/swap calls, same bytes
projects/zc_linux_sort/test/run.sh /path/to/linux/lib/sort.c.orig

# in-kernel comparison with the originals on random inputs (CONFIG_KUNIT=y),
# for the 34 files difftest.sh lists, once they are translated and built
projects/zc_linux_sort/difftest/difftest.sh /path/to/linux && make -C /path/to/linux bzImage
```

Limits:

- A body that follows pointers, calls outside the file or uses asm is a `raw` block, with no ZC safety guarantee. Bodies that only compute are checked. There a division by zero or an over-wide shift traps.
- The translator (`zclang/c_lift_zc64.py`) fails on what it does not handle. On the 6.14 configuration used here it converts 78 of 132 `lib/` files; the kernel built with all 78 boots, unpacks its initramfs in each of the seven compression formats and gives the same KUnit and boot-test results as the original. A file that boots is not yet a file that is right: the `zcdiff` suite covers 34 of them, and the others have only the boot and the kernel's own tests.
- Loops are written as `for` up to `u64` max with `stop`, so their loop bound proves nothing.
- `test/stub/linux/sort.h` is copied from Linux (GPL-2.0).
