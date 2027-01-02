/* gen LINES WRITE_BYTES: numbered lines on stdout, written WRITE_BYTES at a time. */
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static char buf[65536];

int main(int argc, char **argv) {
    long lines = argc > 1 ? atol(argv[1]) : 1000;
    size_t chunk = argc > 2 ? (size_t)atol(argv[2]) : sizeof buf;
    size_t len = 0;
    for (long i = 0; i < lines; i++) {
        char line[64];
        int n = snprintf(line, sizeof line, "%08ld item-%ld\n", (i * 7919) % 100000000, i % 1000);
        for (int k = 0; k < n; k++) {
            buf[len++] = line[k];
            if (len == chunk) {
                if (write(1, buf, len) != (ssize_t)len) return 1;
                len = 0;
            }
        }
    }
    if (len && write(1, buf, len) != (ssize_t)len) return 1;
    return 0;
}
