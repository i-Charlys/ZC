# Deltas between walls (proof of concept, Linux)

N sources send values in random order. The totals of 64 groups must be exact.

* **per source** (the usual shape): one task per source waits for its values,
  then adds its subtotal to its group. One wait per value, then a join.
* **deltas**: no task per source. A value that has not arrived counts for
  nothing; its arrival adds to its group. The program stops at one wall:
  "everything has arrived".

`python3 run.py` rebuilds and reruns everything. Two cores for every program:
one producer, one consumer. All runs of one size print the same checksum.

## What the ZC compiler does here, and what it does not

`walls.zc` is the consumer loop, the totals and the wall; the compiler turns it
into C. The producer, the ring and the one blocking call are hand-written C
(`walls.h`, shared with `walls.c`). The compiler did **not** derive the delta
form from a per-source program, and did not find the wall: both were written by
hand. No table or view is used, a sum needs none.

## Results (KVM x86, 4 virtual CPUs, Go 1.27, Rust 1.100, Tokio 1.55)

4 million values, full speed, median of 5, total time / peak memory:

| | 10 000 sources | 1 000 000 sources |
| :--- | ---: | ---: |
| ZC deltas | 379 ms / 18 MiB | 83 ms / 18 MiB |
| C deltas | 357 ms / 18 MiB | 366 ms / 18 MiB |
| Go deltas | 300 ms / 19 MiB | 284 ms / 19 MiB |
| Tokio deltas | 964 ms / 18 MiB | 573 ms / 18 MiB |
| C per source | 335 ms / 19 MiB | 160 ms / 34 MiB |
| Go per source | 1399 ms / 47 MiB | 3620 ms / 2871 MiB |
| Tokio per source | 1500 ms / 38 MiB | 4551 ms / 1498 MiB |

ZC and C are the same program. Both take either about 83 ms or about 360 ms,
run by run (12 more runs each at 1 000 000): the ring hand-over between the two
virtual cores dominates, so 83 against 366 is not a ZC win.

One value every microsecond, latency from send to counted, median / p99:

| | 10 000 sources | 1 000 000 sources |
| :--- | ---: | ---: |
| ZC deltas | 0.1 / 0.5 µs | 0.1 / 0.5 µs |
| C deltas | 0.3 / 0.6 µs | 0.3 / 0.5 µs |
| Go deltas | 14.5 / 64 µs | 14.6 / 64 µs |
| Tokio deltas | 7.0 / 32 µs | 3.5 / 27 µs |
| C per source | 0.1 / 0.4 µs | 0.4 / 51 000 µs |
| Go per source | 14.6 / 100 µs | 36 / 780 µs |
| Tokio per source | 5.2 / 34 µs | 2.2 / 40 µs |

The ZC and C ring spins before sleeping, and at this rate never sleeps: that
latency is paid in CPU. With `W_SPIN=0` both give about 2.7 / 27 µs.

## Reading

* Dropping the task per source is what saves: at 1 000 000 sources, 80 to 160
  times less memory and at least 10 times less total time than Go or Tokio tasks.
* Go and Tokio get most of that gain when written the same way, and C loses
  little with a state machine per source. The gain is the model's, not ZC's.
* What ZC could add is doing the rewrite itself. That is not built.
* The delta form trusts that each value arrives exactly once.

Known work this is close to: DBSP (delta maintenance), CRDTs (order-free
merge), the CALM theorem (monotone programs need no coordination).
