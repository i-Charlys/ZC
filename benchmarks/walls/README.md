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

The rewrite covers sums, counts, max, min, filters on the value, direct
additions by a key, and two stages using the same operation (`docs/syntax.md`).
Anything else is refused and reported as a wall: there is no fallback that keeps
a task per source for received values yet.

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

## Adaptive batching

`python3 batching.py`. "Adaptive" (`W_QUIET=8`) keeps taking while more values
keep arriving and stops at the first pause of a few hundred nanoseconds.
Median / p99 latency, total time:

| one value every | full speed | 100 ns | 300 ns | 1 µs | 10 µs |
| :--- | ---: | ---: | ---: | ---: | ---: |
| C, take all | 0.3/9 µs, 435 ms | 0.3/0.5 µs, **606 ms** | 0.25/0.4 µs | 0.24/0.4 µs | 0.31/0.9 µs |
| C, adaptive | 2.5/5 µs, 66 ms | 11/26 µs, 400 ms | 0.39/4.1 µs | 0.34/1.2 µs | 0.40/0.9 µs |
| ZC rewritten, take all | 324/402 µs, 41 ms | 0.25/0.9 µs, **552 ms** | 0.25/0.4 µs | 0.24/0.4 µs | 0.31/0.6 µs |
| ZC rewritten, adaptive | 324/397 µs, 36 ms | 12/26 µs, 400 ms | 0.39/4.1 µs | 0.34/1.4 µs | 0.40/0.7 µs |
| Go deltas | 2496/4721 µs, 273 ms | 83/2113 µs, 469 ms | 17/56 µs | 14/64 µs | 14/39 µs |
| Tokio deltas | 3.6/33 µs, 933 ms | 3.5/32 µs, **1140 ms** | 3.5/31 µs | 3.3/20 µs | 2.5/19 µs |

From 300 ns up every program keeps pace and the total is the sending time. At
100 ns the totals in bold are behind the sender, whose wait is not counted in
the latency. Adaptive taking keeps that pace where taking what is there does
not, for about 11 µs of latency; at low load it costs 0.1 µs. It is a setting of
the hand-written C ring, off by default, and Go and Tokio were not tuned.

## How much of the repository's own ZC code this covers

59 `.zc` files, 861 functions, searched for calls that block (receive, wait).
None is written as a `#[task]`, so the tool accepts none as it stands. Of 13
places that wait for incoming data (examples, the zcrudp node, one benchmark):

* 4 only add up what they receive (`04_parallel_chan` twice,
  `08_udp_fbip_generics`, the node's telemetry). They would fit once written as
  tasks; one receives pairs and one `u64`, which `task_recv()` cannot yet.
* 9 need the bytes themselves: decode a datagram, copy packets in arrival order,
  forward them, or run an event loop. No rewrite of totals applies.

So the most frequent reason to refuse is "the data is needed whole, in order".
The sample is small and mostly demos and tests.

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
