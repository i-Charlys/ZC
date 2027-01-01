/* The same two shapes in C.
 *   walls delta   : what walls.zc does
 *   walls classic : one state machine per source, which waits for its `each`
 *                   values and then adds its subtotal to its group
 */
#include "walls.h"

#include <string.h>

struct source { uint32_t got; int64_t sum; };

int main(int argc, char **argv) {
    int classic = argc > 1 && strcmp(argv[1], "classic") == 0;
    w_open();
    int64_t totals[64] = { 0 }, received = 0, finished = 0, expected = w_expected();
    struct source *s = classic ? calloc(w_sources, sizeof *s) : NULL;
    while (classic ? finished < w_count() : received < expected) {
        int64_t n = w_take();
        for (int64_t i = 0; i < n; i++) {
            if (classic) {
                struct source *x = &s[w_src(i)];
                x->sum += w_val(i);
                if (++x->got == w_each) {
                    totals[w_src(i) & 63] += x->sum;
                    finished++;
                }
            } else {
                totals[w_src(i) & 63] += w_val(i);
            }
            w_seen(i);
        }
        received += n;
    }
    int64_t checksum = 0;
    for (int g = 0; g < 64; g++) checksum += (g + 1) * totals[g];
    w_report(checksum);
    return 0;
}
