/* head COUNT: the first COUNT lines of stdin, then leave. */
#include <stdlib.h>
#include <unistd.h>

int main(int argc, char **argv) {
    long left = argc > 1 ? atol(argv[1]) : 10;
    static char in[4096];
    ssize_t got;
    while (left > 0 && (got = read(0, in, sizeof in)) > 0) {
        ssize_t end = 0;
        while (end < got && left > 0)
            if (in[end++] == '\n') left--;
        if (write(1, in, (size_t)end) != end) return 2;
    }
    return 0;
}
