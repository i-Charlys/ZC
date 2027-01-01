/* grep WORD: the lines of stdin containing WORD. Exit 1 when there are none. */
#include <string.h>
#include <unistd.h>

static char in[65536], line[65536], out[65536];
static size_t nout;

static int flush(void) {
    if (nout && write(1, out, nout) != (ssize_t)nout) return -1;
    nout = 0;
    return 0;
}

int main(int argc, char **argv) {
    const char *word = argc > 1 ? argv[1] : "";
    size_t n = 0;
    int found = 0;
    ssize_t got;
    while ((got = read(0, in, sizeof in)) > 0) {
        for (ssize_t i = 0; i < got; i++) {
            if (n < sizeof line - 1) line[n++] = in[i];
            if (in[i] != '\n') continue;
            line[n] = 0;
            if (strstr(line, word)) {
                found = 1;
                if (nout + n > sizeof out && flush()) return 2;
                memcpy(out + nout, line, n);
                nout += n;
            }
            n = 0;
        }
        if (flush()) return 2;
    }
    return got < 0 ? 2 : !found;
}
