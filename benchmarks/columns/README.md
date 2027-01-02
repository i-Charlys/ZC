# What a column write costs

`columns.zc` changes two columns of 1,000,000 rows, 2,000 times. No two rows are
alike, so nothing can be shared between them (`--dump-situations`). `columns.c`
is the same work on two C arrays. Both print the same sum.

`hp` is signed, so `e.hp += 2` is checked for overflow: that is what a ZC program
does by default (`columns_checked.zc`). `columns.zc` writes `+%`, which wraps and
is not checked. Always compare like with like. (`age` is unsigned: never checked.)

x86-64, 4 cores, -O3, one core pinned, median of 11 alternated runs, seconds.
Row creation is included (about 0.02 s in ZC).

| | gcc 13.3 | clang 18.1 |
|---|---|---|
| no check: C (`columns.c`) | 0.55 | 0.55 |
| no check: ZC (`columns.zc`) | 0.57 | 0.57 |
| checked: C, one test per row (`columns_checked.c`) | 1.23 | 1.22 |
| checked: ZC (`columns_checked.zc`) | 0.65 | 0.63 |
| checked: ZC with one test per row, as before | 1.25 | 1.26 |
| ZC before columns were written in place (gcc) | 24 | |

ZC tests the sums of a table loop once per packet of 4096 rows, then runs the
packet with no check if no row can overflow. C written that way by hand does as
well or a little better (0.62 and 0.59): the speed comes from the shape of the
test, which ZC writes for you. This covers `+=` and `-=` on an `i32` column by a
constant, a value fixed for the loop or another column, in a loop with no inner
loop and no impure call. Other checked operations keep their per-row test, and so
do `i64` columns: plain x86-64 compares 64-bit values one at a time, and the first
pass cost more than it saved (up to twice the time).
