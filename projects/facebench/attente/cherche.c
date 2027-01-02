#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
    char path[512], line[4096];
    long found = 0;
    setvbuf(stdout, NULL, _IOLBF, 0);
    FILE *list = fopen(argv[1], "r");
    while (fgets(path, sizeof path, list)) {
        path[strcspn(path, "\n")] = 0;
        FILE *f = fopen(path, "r");
        for (long no = 1; fgets(line, sizeof line, f); no++)
            if (strstr(line, argv[2])) {
                printf("%s:%ld:%s", path, no, line);
                found++;
            }
        fclose(f);
    }
    printf("total %ld\n", found);
}
