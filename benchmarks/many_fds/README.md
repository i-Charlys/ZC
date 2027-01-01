# Thousands of rows, one pipe each (Linux)

`#[task]` rows wait with `task_readable`; a writer process sends to one pipe at a
time. `python3 run.py [/path/to/older/zc]` builds `many_fds.zc` with each
checkout's compiler. The older runtime scanned every row and called `poll`; the
current one goes from each `epoll` event to its row.

KVM x86, 4 vCPU (3 used), Linux 6.18, 20 000 events, median of 5.

| rows | events every | CPU per event, before | after | latency p50, before | after | p99, before | after |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 20 µs | 9.7 µs | 4.0 µs | 16 µs | 12 µs | 42 µs | 28 µs |
| 64 | 5 µs | 5.1 µs | 2.1 µs | 5.4 µs | 5.3 µs | 17 µs | 31 µs |
| 1 024 | 20 µs | 20 µs | 4.4 µs | 254 µs | 13 µs | 359 µs | 48 µs |
| 1 024 | 5 µs | 5.2 µs | 2.5 µs | 277 µs | 5.7 µs | 460 µs | 35 µs |
| 4 000 | 20 µs | 21 µs | 5.6 µs | 3.5 ms | 13 µs | 5.2 ms | 32 µs |
| 4 000 | 5 µs | 5.8 µs | 3.2 µs | 4.0 ms | 6.4 µs | 7.4 ms | 40 µs |
| 9 000 | 20 µs | refused (over 4 096) | 6.9 µs | | 14 µs | | 237 µs |
| 9 000 | 5 µs | refused | 4.4 µs | | 7.2 µs | | 274 µs |

At 9 000 rows the p99 is the check for descriptors closed under a waiter, one
`poll` over all of them every 100 ms. At 64 rows and full speed the p99 went up.
