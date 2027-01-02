#include "common.h"
/* a treap: a search tree on the keys, a heap on random priorities */
typedef struct Node { int64_t key; uint64_t pri; struct Node *l, *r; } Node;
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
static void walk(Node *t, uint64_t *h) {
    if (!t) return;
    walk(t->l, h);
    *h = *h * 31 + (uint64_t)t->key;
    walk(t->r, h);
    free(t);
}
static void run(const char *name, long keys, long ops) {
    Node *root = NULL;
    int64_t size = 0, removed = 0;
    double t = now();
    for (long i = 0; i < ops; i++) {
        int64_t key = next() % (2 * keys);
        uint64_t pri = next();
        if (contains(root, key)) { root = erase(root, key); size--; removed++; }
        else {
            Node *n = malloc(sizeof *n);
            n->key = key; n->pri = pri; n->l = n->r = NULL;
            root = insert(root, n);
            size++;
        }
    }
    uint64_t h = (uint64_t)size * 1000003 + removed;
    walk(root, &h);
    report(name, now() - t, (int64_t)h);
}
int main(void) {
    run("arbre_petit", 1000, 3000000);
    run("arbre_grand", 1000000, 3000000);
}
