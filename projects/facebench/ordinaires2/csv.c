#include "common.h"
static long put(char *s, uint64_t v) {
    char d[24];
    long n = 0;
    do { d[n++] = '0' + v % 10; v /= 10; } while (v);
    for (long i = 0; i < n; i++) s[i] = d[n - 1 - i];
    return n;
}
static void run(const char *name, long rows, int repeat) {
    char *text = malloc(rows * 48);
    long size = 0;
    for (long i = 0; i < rows; i++) {
        size += put(text + size, i);
        text[size++] = ',';
        size += put(text + size, next() % 100);
        text[size++] = ',';
        size += put(text + size, next() % 1000);
        text[size++] = '.';
        uint64_t c = next() % 100;
        text[size++] = '0' + c / 10;
        text[size++] = '0' + c % 10;
        text[size++] = ',';
        size += put(text + size, 1 + next() % 50);
        text[size++] = '\n';
    }
    text[size] = 0;
    double sum[100], t = now();
    int64_t answer = 0;
    for (int r = 0; r < repeat; r++) {
        for (int i = 0; i < 100; i++) sum[i] = 0.0;
        int64_t ids = 0;
        char *p = text, *end = text + size;
        while (p < end) {
            ids += strtol(p, &p, 10);
            long cat = strtol(p + 1, &p, 10);
            double price = strtod(p + 1, &p);
            long qty = strtol(p + 1, &p, 10);
            p++;
            sum[cat] += price * qty;
        }
        answer = ids;
        for (int i = 0; i < 100; i++) answer = answer * 31 + (int64_t)(sum[i] * 100.0 + 0.5);
        answer &= 0xffffffffffff;
    }
    report(name, now() - t, answer);
    free(text);
}
int main(void) {
    run("csv_petit", 100000, 10);
    run("csv_grand", 3000000, 1);
}
