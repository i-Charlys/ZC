#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
    static char buf[1 << 16];
    char path[512];
    long total_lines = 0, total_words = 0;
    setvbuf(stdout, NULL, _IOLBF, 0);
    FILE *list = fopen(argv[1], "r");
    while (fgets(path, sizeof path, list)) {
        path[strcspn(path, "\n")] = 0;
        FILE *f = fopen(path, "rb");
        size_t n = fread(buf, 1, sizeof buf, f);
        fclose(f);
        long lines = 0, words = 0;
        int inside = 0;
        for (size_t i = 0; i < n; i++) {
            int space = buf[i] == ' ' || buf[i] == '\n';
            lines += buf[i] == '\n';
            words += !space && !inside;
            inside = !space;
        }
        printf("%s %ld %ld\n", path, lines, words);
        total_lines += lines;
        total_words += words;
    }
    printf("total %ld %ld\n", total_lines, total_words);
}
