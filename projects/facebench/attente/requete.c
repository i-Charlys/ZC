#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb");
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    rewind(f);
    char *text = malloc(size + 1);
    size = fread(text, 1, size, f);
    text[size] = 0;
    size_t want = strlen(argv[2]);
    long count = 0, sum = 0;
    for (char *p = text; p < text + size; p++) {
        char *cat = strchr(p, ',') + 1;
        char *amount = strchr(cat, ',') + 1;
        long v = strtol(amount, &p, 10);
        if ((size_t)(amount - 1 - cat) == want && !memcmp(cat, argv[2], want)) {
            count++;
            sum += v;
        }
    }
    printf("%ld %ld\n", count, sum);
}
