/* sort: the lines of stdin in byte order. */
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int by_bytes(const void *a, const void *b) {
    const char *x = *(char *const *)a, *y = *(char *const *)b;
    while (*x == *y && *x != '\n') x++, y++;
    return (unsigned char)*x - (unsigned char)*y;
}

int main(void) {
    size_t cap = 1 << 20, len = 0;
    char *data = malloc(cap);
    ssize_t got;
    while ((got = read(0, data + len, cap - len)) > 0) {
        len += (size_t)got;
        if (len == cap) data = realloc(data, cap *= 2);
    }
    size_t lines = 0;
    for (size_t i = 0; i < len; i++) lines += data[i] == '\n';
    char **at = malloc((lines + 1) * sizeof *at);
    size_t k = 0, start = 0;
    for (size_t i = 0; i < len; i++)
        if (data[i] == '\n') at[k++] = data + start, start = i + 1;
    qsort(at, lines, sizeof *at, by_bytes);
    static char out[65536];
    size_t n = 0;
    for (size_t i = 0; i < lines; i++) {
        size_t l = (size_t)((char *)memchr(at[i], '\n', (size_t)(data + len - at[i])) - at[i]) + 1;
        if (n + l > sizeof out) {
            if (write(1, out, n) != (ssize_t)n) return 2;
            n = 0;
        }
        memcpy(out + n, at[i], l);
        n += l;
    }
    if (n && write(1, out, n) != (ssize_t)n) return 2;
    free(at);
    free(data);
    return 0;
}
