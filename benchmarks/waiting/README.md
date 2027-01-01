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

| tasks | ZC table, scan | ZC table, `upto` | same scan, C arrays | C arrays + index by due | state machine + heap (C) | ucontext coroutines (C) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 2.3 ms | 1.8 ms | 1.2 ms | 1.0 ms | 1.0 ms | 1.8 ms |
| 1 000 | 19.3 ms | 3.3 ms | 5.6 ms | 1.1 ms | 1.5 ms | 9.1 ms |
| 10 000 | 191 ms | 25 ms | 46 ms | 1.5 ms | 7.9 ms | 102 ms |
| 16 000 | 315 ms | 47 ms | 74 ms | 1.8 ms | 12.6 ms | 195 ms |

The gap to 8 ms was the implementation, not the model: rows with an index on the
due time (`rows_indexed.c`) are the fastest of all.

"Scan" is the first version: `NextDue.min()` gave the nearest deadline but not
the rows that reached it, so each wake-up read every sleeping row. The view
already keeps those rows in a heap; `for t in NextDue.upto(now)` reads them
from it, and a write to a column no view uses no longer updates views.

Still 3 times the state machine: the table pays a heap update, a hash lookup and
a handle check per wake-up, and column access is about 4 times slower than a C
array (cause not profiled).

## `task.zc`: the same sleepers as an ordinary function

Written as a `#[task]` function; the compiler builds the table, the view and the
loop. Same checksum, best of 5: 36 ms against 25 ms for the hand-written table
at 10 000 tasks, 65 ms against 45 ms at 16 000.
