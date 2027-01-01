/* A server log with lines of different lengths, dates in order, and errors in
 * bursts. gen <bytes> <seed> > access.log */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t s;
static uint64_t rnd(uint64_t n) {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s % n;
}

int main(int argc, char **argv) {
    uint64_t want = strtoull(argv[1], 0, 10), done = 0, ms = 0, line = 0;
    s = strtoull(argv[2], 0, 10) * 2685821657736338717u + 1;
    static char out[1 << 20];
    setvbuf(stdout, out, _IOFBF, sizeof out);
    int burst = 0;
    char path[200], day[32];
    time_t cached = -1;
    while (done < want) {
        ms += rnd(20);
        time_t sec = 1767225600 + (time_t)(ms / 1000);
        if (sec != cached) {
            struct tm tm;
            gmtime_r(&sec, &tm);
            strftime(day, sizeof day, "%Y-%m-%dT%H:%M:%S", &tm);
            cached = sec;
        }
        if (burst == 0 && rnd(200000) == 0) burst = 2000 + (int)rnd(8000);
        int status = rnd(1000) < 12 ? 503 : 200;
        if (burst > 0) {
            burst--;
            status = rnd(100) < 70 ? 502 : 200;
        }
        if (rnd(100000) == 0) status = 418;
        int len = 1 + (int)rnd(rnd(20) == 0 ? 180 : 40);
        for (int i = 0; i < len; i++) path[i] = (char)('a' + rnd(26));
        path[len] = 0;
        done += (uint64_t)printf("%s.%03u 10.%u.%u.%u GET /%s %d %u\n", day, (unsigned)(ms % 1000),
                                 (unsigned)rnd(4), (unsigned)rnd(256), (unsigned)rnd(256), path,
                                 status, (unsigned)rnd(100000));
        line++;
    }
    fprintf(stderr, "%llu lines\n", (unsigned long long)line);
    return 0;
}
