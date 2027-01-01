# Waiting as rows (prototype)

Question: can `sleep`, `wait` and `read` become rows of a `table`, with one
blocking call in the process, and keep their POSIX behaviour?

## Behaviour: `posix_check.py` (Linux)

Eight real child processes with real pipes, one of them killed by `SIGKILL`.
`posix_threads.c` watches them with one thread per child; `posix_table.zc`
does it on one thread with one `poll()`. Every child gives the same events in
both (value read, end of file, exit code or signal, `ECHILD` on a second
`waitpid`), over 20 runs.

`fork` and `pipe` stay the kernel's: a PID, separate memory and signal
delivery cannot be imitated inside one process without breaking POSIX.

Not covered: signals and `EINTR`. A row has no thread identity, so a signal
aimed at one thread has no equivalent.

## Speed: `bench.py`

N tasks sleeping 10 times each on a virtual clock; the three versions print the
same checksum. Best of 5, x86-64 cloud VM, 4 cores, GCC `-O2`:

| tasks | table rows (ZC) | switch state machine (C) | ucontext coroutines (C) |
| ---: | ---: | ---: | ---: |
| 100 | 2.1 ms | 1.0 ms | 1.9 ms |
| 1 000 | 19.4 ms | 1.5 ms | 9.0 ms |
| 10 000 | 191 ms | 8.0 ms | 110 ms |
| 16 000 | 314 ms | 12.7 ms | 221 ms |

The row version loses because each wake-up scans every sleeping row. A view can
give the nearest deadline (`NextDue.min()`) but not the rows that reached it.
Next thing to build: iterate a view's rows, so a wake-up costs only what is due.
