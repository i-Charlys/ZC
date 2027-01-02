#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Item {
    int x;
    int y;
} Item;

static Item *make_items(int n) {
    Item *p = (Item *)malloc((size_t)n * sizeof(Item));
    if (p == NULL) return NULL;
    for (int i = 0; i < n; i++) {
        p[i].x = i + 1;
        p[i].y = 10 * (i + 1);
    }
    return p;
}

static int make_out(Item **out, int n) {
    *out = make_items(n);
    return *out == NULL ? 0 : 1;
}

static int sum_items(const Item *p, int n) {
    int sum = 0;
    for (int i = 0; i < n; i++) sum += p[i].x + p[i].y;
    return sum;
}

int main(void) {
    Item *p = NULL;
    if (!make_out(&p, 4)) return 1;
    Item *q = (Item *)malloc(2 * sizeof(Item));
    if (q == NULL) return 2;
    memcpy(q, p, 2 * sizeof(Item));
    memset(q + 1, 0, sizeof(Item));
    int a = sum_items(p, 4);
    int b = sum_items(q, 2);
    p = (Item *)realloc(p, 8 * sizeof(Item));
    if (p == NULL) return 3;
    for (int i = 4; i < 8; i++) {
        p[i].x = i + 1;
        p[i].y = 10 * (i + 1);
    }
    int c = sum_items(p, 8);
    free(q);
    free(p);
    int repeated = 0;
    for (int k = 0; k < 32; k++) {
        Item *tmp = make_items(3);
        if (tmp == NULL) return 4;
        repeated += sum_items(tmp, 3);
        free(tmp);
    }
    Item *zero = (Item *)malloc(0);
    int zero_nonnull = zero == NULL ? 0 : 1;
    free(zero);
    printf("%d|%d|%d|%d|%d\n", a, b, c, repeated, zero_nonnull);
    return 0;
}
