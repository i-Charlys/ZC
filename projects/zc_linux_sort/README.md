# Linux `lib/sort.c` in ZC

`lib/sort.c` is translated to ZC, compiled back to C by `bin/zc`, and installed in place of the original.

```sh
# in a configured kernel tree (CONFIG_TEST_SORT=y to run the kernel's own test at boot)
projects/zc_linux_sort/build.sh /path/to/linux
make -C /path/to/linux bzImage

# userspace comparison with the original: same cmp/swap calls, same bytes
projects/zc_linux_sort/test/run.sh /path/to/linux/lib/sort.c.orig
```

Limits:

- Every function body is a `raw` block. The translation is faithful and adds no ZC safety guarantee.
- The translator (`zclang/c_lift_zc64.py`) covers what `lib/sort.c` needs and fails on anything else.
- Loops are written as `for` up to `u64` max with `stop`, so their loop bound proves nothing.
- `test/stub/linux/sort.h` is copied from Linux (GPL-2.0).
