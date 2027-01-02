/* Same work as ensemble.zc with a treap on malloc, as in facebench's arbre.c:
 * C has no ordered set of its own. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define KEYS 1000000
#define OPS 3000000

typedef struct Node { int64_t key; uint64_t pri; struct Node *l, *r; } Node;

static uint64_t rng = 1;
static uint64_t next(void) {
    rng = rng * 6364136223846793005u + 1442695040888963407u;
    return rng >> 31;
}
static int64_t draw(void) { return next() % (2 * KEYS); }
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}
static void report(const char *name, double t, int64_t v) {
    printf("%s_ms: %.0f\n%s: %lld\n", name, now() - t, name, (long long)v);
}
static void split(Node *t, int64_t key, Node **l, Node **r) {
    if (!t) { *l = *r = NULL; return; }
    if (t->key < key) { *l = t; split(t->r, key, &t->r, r); }
    else { *r = t; split(t->l, key, l, &t->l); }
}
static Node *merge(Node *l, Node *r) {
    if (!l) return r;
    if (!r) return l;
    if (l->pri > r->pri) { l->r = merge(l->r, r); return l; }
    r->l = merge(l, r->l);
    return r;
}
static int contains(const Node *t, int64_t key) {
    while (t && t->key != key) t = key < t->key ? t->l : t->r;
    return t != NULL;
}
static Node *insert(Node *t, Node *n) {
    if (!t) return n;
    if (n->pri > t->pri) { split(t, n->key, &n->l, &n->r); return n; }
    if (n->key < t->key) t->l = insert(t->l, n);
    else t->r = insert(t->r, n);
    return t;
}
static Node *erase(Node *t, int64_t key) {
    if (t->key == key) {
        Node *rest = merge(t->l, t->r);
        free(t);
        return rest;
    }
    if (key < t->key) t->l = erase(t->l, key);
    else t->r = erase(t->r, key);
    return t;
}
static Node *leaf(int64_t key, uint64_t pri) {
    Node *n = malloc(sizeof *n);
    if (!n) exit(1);
    n->key = key; n->pri = pri; n->l = n->r = NULL;
    return n;
}
static void walk(const Node *t, uint64_t *h) {
    if (!t) return;
    walk(t->l, h);
    *h = *h * 31 + (uint64_t)t->key;
    walk(t->r, h);
}
static void drop(Node *t) {
    if (!t) return;
    drop(t->l);
    drop(t->r);
    free(t);
}

int main(void) {
    Node *root = NULL;
    uint64_t size = 0, removed = 0, prng = 7;
    double t = now();
    for (long i = 0; i < OPS; i++) {
        int64_t key = draw();
        if (contains(root, key)) { root = erase(root, key); size--; removed++; }
        else {
            prng = prng * 6364136223846793005u + 1;
            root = insert(root, leaf(key, prng >> 31));
            size++;
        }
    }
    uint64_t h = size * 1000003 + removed;
    walk(root, &h);
    report("melange", t, h);

    t = now();
    long hits = 0;
    for (long i = 0; i < OPS; i++) hits += contains(root, draw());
    report("cherche", t, hits);

    t = now();
    h = 0;
    for (long i = 0; i < 2 * OPS / KEYS + 1; i++) walk(root, &h);
    report("parcours", t, h);
    drop(root);

    t = now();
    h = 0;
    for (long turn = 0; turn < OPS / KEYS; turn++) {
        Node *f = NULL;
        uint64_t n = 0;
        for (long i = 0; i < KEYS; i++) {
            prng = prng * 6364136223846793005u + 1;
            f = insert(f, leaf(i, prng >> 31));
            n++;
        }
        h = h * 31 + n;
        drop(f);
    }
    report("croissant", t, h);
    return 0;
}
