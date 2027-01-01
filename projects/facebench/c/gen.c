/* gen OUT_A OUT_B : a 1 GiB log, and the same log with 20 bytes changed in place. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint64_t s = 88172645463325252ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t n = (size_t)1 << 30, len = 0;
    char *b = malloc(n + 256);
    static const int codes[8] = {200, 201, 301, 304, 403, 404, 500, 503};
    static const int cum[8] = {80, 84, 86, 90, 92, 96, 99, 100};
    static const char *path[4] = {"/api/v1/items", "/api/v1/users", "/static/app.js", "/health"};
    unsigned long long ts = 1798800000000000ull;
    size_t changed_at = 0;
    while (len < n) {
        uint64_t a = rnd(), c = rnd();
        int p = a % 100, k = 0;
        while (p >= cum[k]) k++;
        int lv = (a >> 8) % 100;
        const char *level = lv < 2 ? "ERROR" : lv < 8 ? "WARN" : "INFO";
        unsigned lat = (a >> 16) % 100 < 99 ? 100 + c % 50000 : 50000 + c % 9000000;
        ts += 1 + (a >> 40) % 900;
        int w = sprintf(b + len, "%llu.%06llu %s %d %u GET %s/%llu user=%llu\n", ts / 1000000, ts % 1000000,
                        level, codes[k], lat, path[(c >> 32) & 3], (unsigned long long)((c >> 34) % 100000),
                        (unsigned long long)((c >> 52) % 4096));
        if (!changed_at && len > n / 2 + 12345 && level[0] == 'I' && w > 50) changed_at = len + 18;
        len += w;
    }
    /* cut to exactly n bytes: pad the last whole line with dots */
    size_t last = n - 1;
    while (b[last - 1] != '\n') last--;
    memset(b + last, '.', n - last - 1);
    b[n - 1] = '\n';
    FILE *f = fopen(argv[1], "wb");
    if (!f || fwrite(b, 1, n, f) != n || fclose(f)) return 1;
    memcpy(b + changed_at, "ERROR 503 99999999 X", 20);
    f = fopen(argv[2], "wb");
    if (!f || fwrite(b, 1, n, f) != n || fclose(f)) return 1;
    printf("%zu\n", changed_at);
    return 0;
}
