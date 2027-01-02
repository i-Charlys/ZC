#include "common.h"
typedef struct Node { int64_t key; struct Node *next; } Node;
static void run(const char *name, long keys, long ops) {
    long cap = 1;
    while (cap < keys) cap *= 2;
    Node **table = calloc(cap, sizeof *table);
    int64_t live = 0, removed = 0;
    double t = now();
    for (long i = 0; i < ops; i++) {
        int64_t key = next() % (2 * keys);
        Node **at = &table[key & (cap - 1)];
        while (*at && (*at)->key != key) at = &(*at)->next;
        if (*at) {
            Node *gone = *at;
            *at = gone->next;
            free(gone);
            live--; removed++;
        } else {
            Node *n = malloc(sizeof *n);
            n->key = key; n->next = NULL;
            *at = n;
            live++;
        }
    }
    int64_t answer = live + removed * 1000;
    for (long s = 0; s < cap; s++)
        for (Node *n = table[s]; n;) { Node *next_n = n->next; answer += n->key; free(n); n = next_n; }
    report(name, now() - t, answer);
    free(table);
}
int main(void) {
    run("allocs_petit", 10000, 10000000);
    run("allocs_grand", 2000000, 10000000);
}
