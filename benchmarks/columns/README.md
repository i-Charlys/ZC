# What a column write costs

`columns.zc` changes two columns of 1,000,000 rows, 2,000 times. No two rows are
alike, so nothing can be shared between them (`--dump-situations`). `columns.c`
is the same work on two C arrays. Both print the same sum.

| gcc 13.3 -O3, x86-64, 4 cores | seconds |
|---|---|
| C | 0.55 |
| ZC | 0.61 |
| ZC before columns were written in place | 24 |

With `e.hp += 2` (overflow checked) in place of `+%`, ZC takes 1.30 s and C with
`__builtin_add_overflow` 1.24 s: the check is what costs, not the table.
