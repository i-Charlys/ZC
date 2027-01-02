#include "common.h"
typedef struct { const char *p; uint32_t len, n; } Slot;
static void run(const char *name, long words, long vocab, int repeat) {
    char *voc = malloc(vocab * 16), *text = malloc(words * 16);
    int *vlen = malloc(vocab * sizeof *vlen);
    for (long i = 0; i < vocab; i++) {
        vlen[i] = 3 + next() % 10;
        for (int j = 0; j < vlen[i]; j++) voc[i * 16 + j] = 'a' + next() % 26;
    }
    long size = 0;
    for (long i = 0; i < words; i++) {
        long w = next() % vocab;
        memcpy(text + size, voc + w * 16, vlen[w]);
        size += vlen[w];
        text[size++] = ' ';
    }
    long cap = 1 << 21;
    Slot *table = malloc(cap * sizeof *table);
    int64_t answer = 0;
    double t = now();
    for (int k = 0; k < repeat; k++) {
        memset(table, 0, cap * sizeof *table);
        long distinct = 0;
        for (long i = 0; i < size; i++) {
            if (text[i] == ' ') continue;
            long start = i;
            uint64_t h = 14695981039346656037u;
            while (i < size && text[i] != ' ') h = (h ^ (uint8_t)text[i++]) * 1099511628211u;
            uint32_t len = i - start;
            long s = h & (cap - 1);
            while (table[s].n && (table[s].len != len || memcmp(table[s].p, text + start, len))) s = (s + 1) & (cap - 1);
            if (!table[s].n) { table[s].p = text + start; table[s].len = len; distinct++; }
            table[s].n++;
        }
        answer = distinct;
        for (long s = 0; s < cap; s++) answer += (int64_t)table[s].n * table[s].n * table[s].len;
    }
    report(name, now() - t, answer);
    free(voc); free(text); free(vlen); free(table);
}
int main(void) {
    run("mots_petit", 1000000, 1000, 10);
    run("mots_grand", 20000000, 500000, 1);
}
