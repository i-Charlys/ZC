# Memory Footprint & Honest Benchmarking

This page explains how ZC uses memory, why one ZC program can show a higher *average peak RSS*
than another language in a benchmark table even though ZC never touches the heap, and how
ZC memory should be measured.

It started with a concrete question: Léandre Baudet's **Crux** benchmark suite
(`LeandreB8/crux`, `docs/benchmarks.md`, 100 runs, `ru_maxrss` via `fork + execvp + wait4`)
reports a lower arithmetic-mean peak RSS for Crux (2701.5 Ko) than for ZC (3094.7 Ko).

> All numbers below were measured on Linux 6.18 x86-64, glibc 2.39, 4 KiB pages, using the
> same `ru_maxrss` method as Crux plus `/proc/<pid>/status` (`VmHWM`) and
> `/proc/<pid>/smaps_rollup` (`RssAnon`, `RssFile`, `PSS`, `USS`) read at process exit
> through `ptrace`. Absolute values differ from a desktop machine (more shared libc pages are
> warm there); the **deltas** reproduced identically on both machines.

---

## 1. Where the gap came from

The total gap is +2,359 Ko summed over the 6 benchmarks (+393 Ko on the mean). It breaks down
into exactly two causes, and neither is the ZC runtime:

| Share | Cause | Details |
|---|---|---|
| **69.9 %** (+1,650 Ko) | The `hashmap.zc` benchmark source | It hard-codes `CAP = 262144` slots (≈4.3 MiB of static arrays). The C and Crux versions grow dynamically and stop at 131,072 slots, because the workload only has **77,721 distinct keys**. The ZC program simply allocated twice the table. |
| **30.1 %** (+709 Ko, ≈128 Ko on each of the 5 small tests) | `printf` vs `fwrite` | ZC's `print_i64` called glibc `printf`; Crux formats into a stack buffer and calls `fwrite`. `printf` makes the process fault in ≈32 KiB more of **shared, read-only** `libc.so.6` code (`vfprintf`). It allocates **0 extra private bytes**, but Linux fault-around plus `ru_maxrss` accounting granularity turn it into a +128 KiB step. Plain C with `printf` shows the same +128 KiB against Crux. |

Controls that confirm it:

| Experiment | `ru_maxrss` |
|---|---|
| Empty program, C (`gcc -O3 -flto`) | 384 KB (`VmHWM` 532 KB, USS 100 KB) |
| Empty program, **ZC** | 384 KB (`VmHWM` 536 KB, USS 104 KB, `VmSize` 2560 KB) |
| Empty program, Crux | 384 KB (`VmHWM` 568 KB, USS 108 KB, `VmSize` 2692 KB — Crux mallocs an args list at startup) |
| Empty program, Rust | 882 KB |
| One integer printed with `write(2)` / `fwrite` / `printf` | 384 / 384 / **512** KB |
| `hashmap`, ZC source as published (262k slots) | 4,855 KB |
| `hashmap`, ZC with 131k slots | **2,560 KB** (C: 3,727 KB, Crux: 3,718 KB) |
| `hashmap`, ZC `std/vmem` SwissMap (dynamic) | 3,740 KB |
| 100k distinct keys: Crux dict (grows to 262k at 70 % load) vs ZC SwissMap (87.5 % load, stays at 131k) | 7,140 KB vs **3,744 KB** |
| Small benchmarks after switching ZC printing to `fwrite` | 5/5 exact ties with Crux |

**Conclusion:** with an equivalent `hashmap.zc` and non-`printf` output, ZC's peak RSS
matches or beats Crux on every benchmark. The gap was the benchmark source plus one libc call,
not ZC's memory model.

---

## 2. Why "average peak RSS" alone is a weak metric

You suspected this, and it is right for five separate reasons:

1. **The arithmetic mean is dominated by the biggest test.** One 5–7 MB benchmark (`hashmap`)
   produced 70 % of the whole gap; a single 64 MB workload would make the other tests
   invisible. Ratios across differently sized workloads should be combined with a
   **geometric mean** (Fleming & Wallace, CACM 1986). By that measure, ZC/C was already
   1.038× *with* the oversized hashmap.
2. **RSS counts shared pages.** `ru_maxrss` / `VmHWM` include `ld.so` and `libc.so.6` pages
   that are shared with every other process. On `fib`, ZC and Crux had **identical private
   memory** (USS 112 KB, `RssAnon` 100 KB), yet `ru_maxrss` showed ZC 33 % higher.
3. **Coarse accounting granularity.** Linux updates per-task RSS counters in batches, so
   `ru_maxrss` moves in steps (128 KiB here). Differences smaller than a step are noise.
4. **The libc floor drowns microbenchmarks.** On `fib`, `particles`, `strings` and `arenas`,
   85–95 % of the measured RSS is dynamic loader + libc startup, not program data.
5. **It ignores time.** What a machine pays for is memory × duration (cloud GB-seconds,
   tenants per host, DRAM energy). On Crux's own published numbers the **memory–time product**
   is **0.0565 MiB·s for ZC vs 0.1866 MiB·s for Crux (3.3× better)** over the 6 tests, and
   0.0557 vs 0.0640 MiB·s (1.15× better) excluding `fib`. (`fib` is excluded in the second
   figure because ZC legitimately rewrites the linear recurrence into O(log n) matrix
   exponentiation, 0.39 ms vs 63.8 ms, which would otherwise dominate.)

### Recommended reporting

Report a tuple per benchmark and aggregate each column with a geometric mean of ratios
against a reference (C):

| Column | Source | Why |
|---|---|---|
| Median time | wall clock, ≥ 15 runs | performance |
| Peak RSS | `ru_maxrss` or `VmHWM` | comparability with existing tables |
| Peak / exit **USS** | `smaps_rollup` (`Private_*`) | memory the program really owns |
| **Memory–time** (MiB·s) | `VmHWM × time` (or sampled ∫RSS dt) | capacity cost |

Also check that outputs are bit-identical across languages and that every implementation uses
the same data-structure capacity — the `hashmap` case shows how easily that slips.

---

## 3. How ZC itself uses memory

| Mechanism | Effect on RSS |
|---|---|
| No heap in generated code | No allocator metadata, no fragmentation, no GC headroom. |
| Locals ≥ 4 KiB in non-recursive functions are promoted to `static` (`.bss`) | Cheap and stack-safe, but the pages stay resident until exit. Large buffers in non-`main` functions are now released with `madvise(MADV_DONTNEED)` at scope exit. |
| Arenas / regions (`region {}`, `T[..]`) | O(1) release; storage strategy chosen by the compiler (see `syntax.md` §19). |
| `ZcVmemRegion` (`std/vmem`) | Reserves virtual address space; physical RSS grows only with touched pages (1 GiB reserved, 64 KiB touched → 156 KB `RssAnon`). Page size is queried at runtime (16 KiB on Apple Silicon). |
| `std/io` printing | Formats into a stack buffer, no `printf`, no allocation. |

### Changes made after the investigation

- `print_i64` no longer calls `printf` (removes the +128 KiB `ru_maxrss` step).
- The standard shim (`csrc/zclang_std_shim.c`) can be compiled selectively
  (`-DZC_STD_SELECTIVE` + `-DZC_STD_NEED_<MODULE>`): a program that only prints no longer drags
  in the ≈7.7 MiB of static `io_uring` pools. *(Wiring this automatically into every
  `zc --emit-lib` build is still open; normal executables already strip unused sections with
  `--gc-sections`.)*
- Large promoted `.bss` buffers outside `main` are returned to the OS when their scope ends.
- Several runtime structures (`ZcSwissMap`, FBIP slabs, packed buffers) stopped zeroing
  memory they had not used yet.

### Known remaining costs

- Compiling with `--flto` makes GCC process the whole runtime shim: the compiler process peaks at
  ≈87 MB vs ≈17 MB for plain `gcc -O3 -flto` on the same benchmark. This is a compile-time cost
  only, not a cost to the produced binary.
- `benchmarks/zc_vs_c_vs_rust.py` still reports time and binary size only; it should gain the
  memory columns above.

---

## 4. Reproducing

```text
# peak RSS the way the Crux suite measures it
/usr/bin/time -f "%M KB" ./prog

# private vs shared memory at exit (Linux)
grep -E 'Rss|Pss|Private' /proc/<pid>/smaps_rollup
```

For exit-time numbers, stop the process at exit with `ptrace(PTRACE_O_TRACEEXIT)` (or run it
under `gdb -batch -ex 'catch syscall exit_group'`) and read `/proc/<pid>/status` and
`smaps_rollup` before it disappears.
