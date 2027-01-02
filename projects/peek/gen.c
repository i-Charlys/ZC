/* gen MODE BYTES: lines of JSON on stdout, the true count of "age above 30" on stderr.
 * short  {"id":N,"age":A,"name":"abc"}        A from 0 to 99
 * fixed  the same, every line 40 bytes (spaces, still JSON)
 * long   {"id":N,"age":A,"bio":"..."}         60 000 to 60 200 letters
 * sorted  as short, age rising through the file
 * grouped as short, age above 30 only in one stretch of 1 % of the file */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc, char **argv) {
    static char bio[70000];
    uint64_t r = 1, want = strtoull(argv[2], 0, 10), n = 0, above = 0, lines = 0;
    memset(bio, 'x', sizeof bio - 1);
    for (long i = 0; n < want; i++, lines++) {
        r = r * 6364136223846793005u + 1442695040888963407u;
        int age = (int)((r >> 33) % 100);
        if (!strcmp(argv[1], "sorted")) age = (int)(n * 100 / want);
        if (!strcmp(argv[1], "grouped")) age = n * 100 / want == 40 ? 99 : 5;
        above += age > 30;
        if (!strcmp(argv[1], "fixed")) n += printf("{\"id\":%9ld,\"age\":%3d,\"name\":\"abc\"}\n", i, age);
        else if (!strcmp(argv[1], "long")) n += printf("{\"id\":%ld,\"age\":%d,\"bio\":\"%.*s\"}\n", i, age, 60000 + (int)((r >> 5) % 200), bio);
        else n += printf("{\"id\":%ld,\"age\":%d,\"name\":\"abc\"}\n", i, age);
    }
    fprintf(stderr, "%llu %llu\n", (unsigned long long)above, (unsigned long long)lines);
    return 0;
}
