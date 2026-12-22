/* zc_slab_c: Dynamic-page bitmap & slab page allocator (freestanding C11). */
#include <stdint.h>

#define ZC_SLAB_MAX_PAGES 256

static uint8_t zc_slab_bitmap[ZC_SLAB_MAX_PAGES];
static uint64_t zc_slab_pg_size = 4096ULL;
static int zc_slab_used = 0;

void slab_init(uint64_t page_size) {
    int i;
    zc_slab_pg_size = (page_size > 0ULL) ? page_size : 4096ULL;
    zc_slab_used = 0;
    for (i = 0; i < ZC_SLAB_MAX_PAGES; ++i) {
        zc_slab_bitmap[i] = 0;
    }
}

int slab_alloc_pages(int count) {
    int i;
    int run = 0;
    int start = 0;
    if (count <= 0 || count > ZC_SLAB_MAX_PAGES) {
        return -1;
    }
    for (i = 0; i < ZC_SLAB_MAX_PAGES; ++i) {
        if (zc_slab_bitmap[i] == 0) {
            if (run == 0) {
                start = i;
            }
            run = run + 1;
            if (run == count) {
                int j;
                for (j = start; j < start + count; ++j) {
                    zc_slab_bitmap[j] = 1;
                }
                zc_slab_used = zc_slab_used + count;
                return start;
            }
        } else {
            run = 0;
        }
    }
    return -1;
}

int slab_free_pages(int idx, int count) {
    int j;
    if (idx < 0 || count <= 0 || idx + count > ZC_SLAB_MAX_PAGES) {
        return -1;
    }
    for (j = idx; j < idx + count; ++j) {
        if (zc_slab_bitmap[j] != 0) {
            zc_slab_bitmap[j] = 0;
            zc_slab_used = zc_slab_used - 1;
        }
    }
    return 0;
}

int slab_used_pages(void) {
    return zc_slab_used;
}

int slab_total_pages(void) {
    return ZC_SLAB_MAX_PAGES;
}

uint64_t slab_page_size(void) {
    return zc_slab_pg_size;
}

int slab_selftest(void) {
    int a;
    int b;
    slab_init(16384ULL);
    a = slab_alloc_pages(4);
    b = slab_alloc_pages(8);
    if (a != 0 || b != 4 || slab_used_pages() != 12) {
        return 0;
    }
    if (slab_free_pages(a, 4) != 0 || slab_used_pages() != 8) {
        return 0;
    }
    a = slab_alloc_pages(2);
    if (a != 0 || slab_used_pages() != 10) {
        return 0;
    }
    return 1;
}
