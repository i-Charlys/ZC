#include "common.h"
static void run(const char *name, long v, int sources) {
    long e = v * 8;
    int32_t *src = malloc(e * 4), *dst = malloc(e * 4), *edges = malloc(e * 4), *queue = malloc(v * 4), *dist = malloc(v * 4);
    int64_t *first = calloc(v + 1, 8), *fill = malloc(v * 8);
    for (long i = 0; i < e; i++) { src[i] = next() % v; dst[i] = next() % v; first[src[i] + 1]++; }
    for (long i = 0; i < v; i++) first[i + 1] += first[i];
    memcpy(fill, first, v * 8);
    for (long i = 0; i < e; i++) edges[fill[src[i]]++] = dst[i];
    int64_t answer = 0;
    double t = now();
    for (int k = 0; k < sources; k++) {
        memset(dist, -1, v * 4);
        long head = 0, tail = 0, s = (long)k * 7919 % v;
        dist[s] = 0;
        queue[tail++] = s;
        while (head < tail) {
            int32_t u = queue[head++];
            answer += dist[u];
            for (int64_t i = first[u]; i < first[u + 1]; i++) {
                int32_t w = edges[i];
                if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[tail++] = w; }
            }
        }
        answer += tail;
    }
    report(name, now() - t, answer);
    free(src); free(dst); free(edges); free(queue); free(dist); free(first); free(fill);
}
int main(void) {
    run("graphe_petit", 10000, 500);
    run("graphe_grand", 2000000, 5);
}
