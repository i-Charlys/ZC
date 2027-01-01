# Reloading code (POSIX)

`zc reload.zc -o reload && ./reload`: a table of 1 048 576 rows handed to new
code. Five runs on a KVM x86 virtual machine: 53 to 61 ms from `zc_reload` to
the first line of the new program, the time to write the tables to memory and
read them back. Nothing is processed during that time.
