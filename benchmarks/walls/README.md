# Deltas between walls (proof of concept, Linux)

N sources send values in random order. The totals of 8 groups must be exact.

* **per source** (the usual shape): one task per source waits for its values,
  then adds its subtotal to its group. One wait per value, then a join.
* **deltas**: no task per source. A value that has not arrived counts for
  nothing; its arrival adds to its group. The program stops at one wall:
  "everything has arrived".

`python3 run.py` rebuilds and reruns everything. Two cores for every program:
one producer, one consumer. All runs of one size print the same checksum.

## Who writes the delta form

* `per_source.zc` is written per source, with `#[task]` and `task_recv()`. The
  **compiler** proves the values can be counted in any order and builds no task
  at all. `zc per_source.zc --walls` says why.
* `walls.zc` is the delta loop written by hand.
* The producer, the ring and the one blocking call are hand-written C
  (`walls.h`, shared with `walls.c`).

The rewrite covers one shape (totals, a loop that receives and adds, additions
into a table). Anything else is refused and reported as a wall: there is no
fallback that keeps a task per source for received values yet.

## Results (KVM x86, 4 virtual CPUs, Go 1.27, Rust 1.100, Tokio 1.55)

4 million values at full speed, median of 15 interleaved runs:
total time (p10..p90) / peak memory.

| | 10 000 sources | 1 000 000 sources |
| :--- | ---: | ---: |
| ZC per source (rewritten) | 44 ms (40..51) / 18 MiB | 44 ms (41..51) / 19 MiB |
| ZC deltas (by hand) | 355 ms (84..445) / 18 MiB | 359 ms (83..443) / 18 MiB |
| C deltas | 353 ms (223..405) / 18 MiB | 356 ms (217..408) / 18 MiB |
| Go deltas | 285 ms / 19 MiB | 284 ms / 19 MiB |
| Tokio deltas | 937 ms / 18 MiB | 931 ms / 18 MiB |
| C per source | 447 ms / 19 MiB | 156 ms / 34 MiB |
| Go per source | 1361 ms / 47 MiB | 3255 ms / 2870 MiB |
| Tokio per source | 2016 ms / 38 MiB | 3670 ms / 1498 MiB |

One value every microsecond, latency from send to counted, median / p99:

| | 10 000 sources | 1 000 000 sources |
| :--- | ---: | ---: |
| ZC per source (rewritten) | 0.2 / 0.5 µs | 0.3 / 0.5 µs |
| ZC deltas | 0.3 / 0.4 µs | 0.3 / 0.5 µs |
| C deltas | 0.3 / 0.4 µs | 0.2 / 0.5 µs |
| Go deltas | 13.8 / 62 µs | 13.8 / 62 µs |
| Tokio deltas | 3.2 / 20 µs | 3.2 / 20 µs |
| C per source | 0.2 / 0.4 µs | 0.4 / 47 000 µs |
| Go per source | 13.6 / 84 µs | 34 / 330 µs |
| Tokio per source | 5.1 / 31 µs | 2.6 / 35 µs |

The ZC and C ring spins before sleeping, and at this rate never sleeps: that
latency is paid in CPU. With `W_SPIN=0` C deltas gives about 2.7 / 27 µs.

## Why full-speed times jump from 80 to 400 ms

The time is the hand-over between the two cores, not the additions, and it
depends on how many values are taken at once. A consumer that catches up takes
one or two at a time and both cores fight over the same cache lines. A slower
consumer takes hundreds at once: that is why the rewritten program, which does
more work per value, finishes 8 times sooner. `W_BATCH` makes the consumer
wait a moment for that many values (C deltas, 1 000 000 sources, 15 runs each):

| `W_BATCH` | 1 | 4 | 16 | 64 |
| :--- | ---: | ---: | ---: | ---: |
| usual total time | 400 ms | 51 or 380 ms | 270 ms | 35 ms |
| best runs | 93 ms | 51 ms | 41 ms | 35 ms |

At one value per microsecond, `W_BATCH=64` raises the median latency from
0.3 to 7.5 µs. The two speeds at a given size are not fully explained: the
core-to-core delay measured on this virtual machine moves between 45 and
125 ns, probably as the host moves the virtual cores (not proven).

So the full-speed rows above compare batch sizes more than languages, and are
not evidence that any of them is faster.

## Reading

* Dropping the task per source is what saves: at 1 000 000 sources, 80 to 160
  times less memory than Go or Tokio tasks, and about 10 times less total time.
* Go and Tokio get the same when written that way by hand. The compiler does it
  from the per-source text, for the one shape above.
* The delta form trusts that each value arrives exactly once, and the totals
  are partial until `source_pending()` is 0.

Known work this is close to: DBSP (delta maintenance), CRDTs (order-free
merge), the CALM theorem (monotone programs need no coordination), and fusion
or deforestation in functional compilers.
