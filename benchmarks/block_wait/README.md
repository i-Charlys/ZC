# Waiting for a whole block (Linux)

`gcc -O2 -pthread block_wait.c && ./a.out`. Does waiting through a page fault
(`userfaultfd`) win once one fault covers a whole block of rows? Compared with a
futex on a block counter, at the same block size. KVM x86.

Reader asleep each time, CPU per row:

| rows per block | 1 | 7 | 64 | 512 | 2048 | 8192 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| futex | 9612 ns | 1485 ns | 168 ns | 22 ns | 5.9 ns | 2.0 ns |
| fault | 28771 ns | 4504 ns | 481 ns | 61 ns | 17 ns | 6.2 ns |

Grouping is what wins, not the fault: the futex is about 3 times cheaper at
every size. Waiting for a block to fill adds latency (median 60 to 530 µs with a
0.1 to 1 ms deadline), where taking whatever is there gives 2.5 to 12 µs.
