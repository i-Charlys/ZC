#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(int argc, char **argv) {
    const char *mode = argv[1];
    char line[128];
    setvbuf(stdout, NULL, _IOLBF, 0);
    if (!strcmp(mode, "lente")) {
        long v = 0;
        for (int batch = 0; batch < 100; batch++) {
            for (int i = 0; i < 20; i++, v++) printf("%ld %ld\n", v, v * 7919 % 1000);
            usleep(5000);
        }
    } else if (!strcmp(mode, "rapide")) {
        for (long v = 0; v < 2000000; v++) printf("%ld %ld\n", v, v * 7919 % 1000);
    } else if (!strcmp(mode, "filtre")) {
        while (fgets(line, sizeof line, stdin))
            if (strtol(line, NULL, 10) % 4 == 0) fputs(line, stdout);
    } else {
        long n = 0, sum = 0;
        while (fgets(line, sizeof line, stdin)) {
            sum += strtol(strchr(line, ' ') + 1, NULL, 10);
            if (n++ % 100 == 0) printf("%ld %ld\n", n, sum);
        }
        printf("total %ld %ld\n", n, sum);
    }
}
