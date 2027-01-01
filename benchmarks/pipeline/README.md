# Pipelines (prototypes, Linux)

## `run.py`: four unmodified C programs in one process

`gen`, `grep`, `sort`, `head` with kernel pipes, then linked into one process
with memory pipes (`fused.c`). Output bytes and exit statuses (including 141 for
`SIGPIPE`) are equal. Programs using `stdio`, `fork` or signals are not covered,
and from outside the fused version is one PID, one address space, one core.

Best of 5, 4-core x86-64 cloud VM:

| case | kernel pipes | one process |
| :--- | ---: | ---: |
| gen\|grep\|sort, 100 lines | 2.8 ms | 1.0 ms |
| gen\|grep\|sort, 1M lines | 87 ms | 98 ms |
| gen\|grep\|sort, 10M lines | 881 ms | 1006 ms |
| gen\|grep, 64-byte writes | 164 ms | 109 ms |

Not a default: merged programs share every right and crash together.

## `ring_bound.c`: two processes, shared memory instead of the pipe

An upper bound only. 64 MiB, best of 3, same machine:

| bytes per write | pipe | ring |
| ---: | ---: | ---: |
| 64 | 471 ms | 181 ms |
| 4096 | 30 ms | 23 ms |
| 65536 | 32 ms | 22 ms |

The ring keeps isolation and parallelism but is not a POSIX pipe yet: no end of
file when a writer dies, no `SIGPIPE`, `poll`, `PIPE_BUF` or inherited
descriptor, and it spins before sleeping, so it burns CPU while it waits.
Without the spin, waking the reader at each small write was far slower than the
pipe.
