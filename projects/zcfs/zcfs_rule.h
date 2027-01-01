/* What the compiled rules give the file system. */
#include <stdint.h>

enum { ZCFS_FILTER = 1, ZCFS_COUNT = 2, ZCFS_MAP = 3, ZCFS_BYTE = 4 };

typedef struct {
    const char *name;
    int kind;
    /* FILTER: 1 keeps the line. COUNT: the key's length, its start in *out.
     * MAP: the bytes written to out. BYTE: writes the n bytes of in, changed. */
    int64_t (*fn)(const uint8_t *in, int64_t n, uint8_t *out, int64_t cap);
} ZcfsRule;
