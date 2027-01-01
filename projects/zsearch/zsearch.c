/* zsearch: a tree of text files frozen into one file that answers "where is this
 * string" by opening only the parts that can hold it.
 *
 *   zsearch pack DIR OUT.zs        zsearch find OUT.zs STRING
 *
 * The text is cut at line ends into parts of about 64 KiB, each compressed on
 * its own with zstd. A part marks, for every three bytes in a row that it holds,
 * one bit out of 65536. The marks of all parts are stored turned sideways, one
 * row per bit with one column per part, so a search ANDs the few rows of its
 * own three-byte groups and gets the parts to open. A mark can be shared by two
 * groups (a part opened for nothing), never missing (no match is lost).
 * POSIX, libzstd. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <ftw.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <zstd.h>

#define PART (64 * 1024)
#define BITS 65536u
#define THREADS 4
#define MAGIC 0x3168637261655A53ULL

typedef struct {
    uint64_t magic, parts, words; /* words of 64 bits in a row */
    uint64_t index_off, sums_off, rows_off, data_off, check;
} Header;

typedef struct {
    uint64_t off;
    uint32_t packed, raw;
} Part;

static void die(const char *what) {
    fprintf(stderr, "zsearch: %s\n", what);
    exit(2);
}

static uint64_t sum64(const void *p, size_t n) {
    const uint8_t *b = p;
    uint64_t h = 0x9E3779B97F4A7C15u ^ n, w;
    for (; n >= 8; b += 8, n -= 8) {
        memcpy(&w, b, 8);
        h = (h ^ w) * 0xFF51AFD7ED558CCDu;
        h ^= h >> 29;
    }
    while (n--) h = (h ^ *b++) * 0x100000001B3u;
    return h;
}

static uint32_t mark_of(const uint8_t *p) {
    uint32_t t = (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16;
    return (t * 2654435761u) >> 16;
}

static void *more(void *p, size_t *cap, size_t need, size_t one) {
    if (need <= *cap) return p;
    while (*cap < need) *cap = *cap ? 2 * *cap : 1024;
    p = realloc(p, *cap * one);
    if (!p) die("out of memory");
    return p;
}

/* ------------------------------------------------------------------ pack */

static char **files;
static size_t nfiles, cfiles;

static int note(const char *path, const struct stat *st, int type, struct FTW *f) {
    (void)f;
    if (type == FTW_F && S_ISREG(st->st_mode)) {
        files = more(files, &cfiles, nfiles + 1, sizeof *files);
        files[nfiles++] = strdup(path);
    }
    return 0;
}

static int by_name(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }

/* The part being filled: for each piece of a file, "name\0", its first line
 * number and its length; then the text of all pieces. */
static uint8_t *heads, *text;
static size_t nheads, cheads, ntext, ctext, npieces;
static Part *parts;
static uint64_t *marks; /* BITS/64 words per part, before turning */
static size_t nparts, cparts, cmarks;
static FILE *data;
static uint64_t data_len;
static uint64_t pending[BITS / 64];

static void put_head(const void *p, size_t n) {
    heads = more(heads, &cheads, nheads + n, 1);
    memcpy(heads + nheads, p, n);
    nheads += n;
}

static void add_piece(const char *name, uint32_t line, const uint8_t *p, size_t n) {
    uint32_t len = (uint32_t)n;
    put_head(name, strlen(name) + 1);
    put_head(&line, 4);
    put_head(&len, 4);
    text = more(text, &ctext, ntext + n, 1);
    memcpy(text + ntext, p, n);
    ntext += n;
    npieces++;
    for (size_t i = 0; i + 3 <= n; i++) {
        if (p[i + 2] == '\n' || p[i + 1] == '\n' || p[i] == '\n') continue;
        uint32_t m = mark_of(p + i);
        pending[m / 64] |= 1ULL << (m % 64);
    }
}

static void flush(ZSTD_CCtx *z) {
    if (!npieces) return;
    size_t raw = 4 + nheads + ntext;
    uint8_t *plain = malloc(raw), *packed = malloc(ZSTD_compressBound(raw));
    uint32_t count = (uint32_t)npieces;
    memcpy(plain, &count, 4);
    memcpy(plain + 4, heads, nheads);
    memcpy(plain + 4 + nheads, text, ntext);
    size_t n = ZSTD_compress2(z, packed, ZSTD_compressBound(raw), plain, raw);
    if (ZSTD_isError(n) || fwrite(packed, 1, n, data) != n) die("cannot write");
    parts = more(parts, &cparts, nparts + 1, sizeof *parts);
    parts[nparts] = (Part){data_len, (uint32_t)n, (uint32_t)raw};
    marks = more(marks, &cmarks, (nparts + 1) * (BITS / 64), 8);
    memcpy(marks + nparts * (BITS / 64), pending, sizeof pending);
    data_len += n;
    nparts++;
    nheads = ntext = npieces = 0;
    memset(pending, 0, sizeof pending);
    free(plain);
    free(packed);
}

static int pack(const char *dir, const char *out) {
    if (nftw(dir, note, 64, FTW_PHYS)) die("cannot walk the directory");
    qsort(files, nfiles, sizeof *files, by_name);
    ZSTD_CCtx *z = ZSTD_createCCtx();
    ZSTD_CCtx_setParameter(z, ZSTD_c_compressionLevel, 6);
    ZSTD_CCtx_setParameter(z, ZSTD_c_checksumFlag, 1);
    data = tmpfile();
    size_t skip = strlen(dir), cap = 0, raw_total = 0, kept = 0;
    while (skip && dir[skip - 1] == '/') skip--;
    uint8_t *buf = NULL;
    for (size_t f = 0; f < nfiles; f++) {
        struct stat st;
        int fd = open(files[f], O_RDONLY);
        if (fd < 0 || fstat(fd, &st)) die(files[f]);
        buf = more(buf, &cap, (size_t)st.st_size + 1, 1);
        size_t size = 0;
        for (ssize_t r; size < (size_t)st.st_size && (r = read(fd, buf + size, (size_t)st.st_size - size)) > 0;)
            size += (size_t)r;
        close(fd);
        if (memchr(buf, 0, size)) continue; /* not text */
        const char *name = files[f] + skip;
        while (*name == '/') name++;
        uint32_t line = 1;
        kept++;
        raw_total += size;
        for (size_t at = 0; at < size;) {
            size_t room = ntext < PART ? PART - ntext : 0, n = size - at;
            if (n > room) {
                const uint8_t *nl = room ? memrchr(buf + at, '\n', room) : NULL;
                if (nl) n = (size_t)(nl - (buf + at)) + 1;
                else if (npieces) {
                    flush(z);
                    continue;
                } else { /* one line longer than a part */
                    nl = memchr(buf + at + room, '\n', n - room);
                    if (nl) n = (size_t)(nl - (buf + at)) + 1;
                }
            }
            add_piece(name, line, buf + at, n);
            for (size_t i = at; i < at + n; i++) line += buf[i] == '\n';
            at += n;
            if (ntext >= PART) flush(z);
        }
    }
    flush(z);

    size_t words = (nparts + 63) / 64;
    uint64_t *rows = calloc((size_t)BITS * words + 1, 8), *sums = malloc(BITS * 8);
    for (size_t p = 0; p < nparts; p++)
        for (size_t w = 0; w < BITS / 64; w++)
            for (uint64_t m = marks[p * (BITS / 64) + w]; m; m &= m - 1)
                rows[(w * 64 + (size_t)__builtin_ctzll(m)) * words + p / 64] |= 1ULL << (p % 64);
    for (size_t b = 0; b < BITS; b++) sums[b] = sum64(rows + b * words, words * 8) ^ b;

    Header h = {MAGIC, nparts, words, sizeof h, 0, 0, 0, 0};
    h.sums_off = h.index_off + nparts * sizeof(Part);
    h.rows_off = h.sums_off + BITS * 8;
    h.data_off = h.rows_off + (uint64_t)BITS * words * 8;
    h.check = sum64(&h, sizeof h - 8) ^ sum64(parts, nparts * sizeof(Part));
    FILE *o = fopen(out, "wb");
    if (!o) die("cannot create the output");
    fwrite(&h, sizeof h, 1, o);
    fwrite(parts, sizeof(Part), nparts, o);
    fwrite(sums, 8, BITS, o);
    fwrite(rows, 8, (size_t)BITS * words, o);
    rewind(data);
    char block[1 << 16];
    for (size_t n; (n = fread(block, 1, sizeof block, data)) > 0;) fwrite(block, 1, n, o);
    if (fflush(o) || ferror(o) || fclose(o)) die("cannot write");
    printf("%zu files, %zu bytes of text, %zu parts: index %llu bytes, data %llu bytes\n", kept, raw_total, nparts,
           (unsigned long long)h.data_off, (unsigned long long)data_len);
    return 0;
}

/* ------------------------------------------------------------------ find */

typedef struct {
    char *out;
    size_t len;
} Found;

static const uint8_t *image;
static size_t image_len;
static const Header *head;
static const Part *table;
static const char *want;
static size_t want_len;
static uint32_t *open_parts;
static Found *found;
static size_t nopen, next_part;

static void search_part(size_t i, ZSTD_DCtx *z, uint8_t **plain, size_t *cap) {
    const Part *p = &table[open_parts[i]];
    size_t room = image_len - head->data_off;
    if (p->off > room || p->packed > room - p->off) die("the file is cut short");
    *plain = more(*plain, cap, p->raw, 1);
    size_t n = ZSTD_decompressDCtx(z, *plain, p->raw, image + head->data_off + p->off, p->packed);
    if (ZSTD_isError(n) || n != p->raw || n < 4) die("a part is damaged");
    uint32_t count;
    memcpy(&count, *plain, 4);
    /* Walk the heads once to find the text, never past the end of the part. */
    const uint8_t *h = *plain + 4, *body = h, *limit = *plain + n;
    uint64_t total = 0;
    for (uint32_t k = 0; k < count; k++) {
        const uint8_t *nul = memchr(body, 0, (size_t)(limit - body));
        if (!nul || limit - nul < 9) die("a part is damaged");
        uint32_t len;
        memcpy(&len, nul + 5, 4);
        total += len;
        body = nul + 9;
    }
    if (total > (uint64_t)(limit - body)) die("a part is damaged");
    FILE *out = open_memstream(&found[i].out, &found[i].len);
    for (uint32_t k = 0; k < count; k++) {
        const char *name = (const char *)h;
        h += strlen(name) + 1;
        uint32_t line, len;
        memcpy(&line, h, 4);
        memcpy(&len, h + 4, 4);
        h += 8;
        const uint8_t *end = body + len, *at = body, *counted = body;
        while (at < end) {
            const uint8_t *hit = memmem(at, (size_t)(end - at), want, want_len);
            if (!hit) break;
            const uint8_t *start = hit;
            while (start > body && start[-1] != '\n') start--;
            const uint8_t *stop = memchr(hit, '\n', (size_t)(end - hit));
            if (!stop) stop = end;
            for (; counted < start; counted++) line += *counted == '\n';
            fprintf(out, "%s:%u:", name, line);
            fwrite(start, 1, (size_t)(stop - start), out);
            fputc('\n', out);
            at = stop + 1;
        }
        body = end;
    }
    fclose(out);
}

static void *searcher(void *arg) {
    (void)arg;
    ZSTD_DCtx *z = ZSTD_createDCtx();
    uint8_t *plain = NULL;
    size_t cap = 0;
    for (size_t i; (i = __atomic_fetch_add(&next_part, 1, __ATOMIC_RELAXED)) < nopen;)
        search_part(i, z, &plain, &cap);
    free(plain);
    ZSTD_freeDCtx(z);
    return NULL;
}

static int find(const char *path, const char *string) {
    int fd = open(path, O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) || (size_t)st.st_size < sizeof(Header)) die("cannot open");
    image_len = (size_t)st.st_size;
    image = mmap(NULL, image_len, PROT_READ, MAP_PRIVATE, fd, 0);
    if (image == MAP_FAILED) die("cannot map");
    head = (const Header *)image;
    if (head->magic != MAGIC || head->parts > image_len / sizeof(Part) || head->words != (head->parts + 63) / 64
        || head->index_off != sizeof(Header) || head->sums_off != head->index_off + head->parts * sizeof(Part)
        || head->rows_off != head->sums_off + BITS * 8 || head->data_off != head->rows_off + BITS * head->words * 8
        || head->data_off > image_len)
        die("not a zsearch file, or a damaged one");
    table = (const Part *)(image + head->index_off);
    if (head->check != (sum64(head, sizeof *head - 8) ^ sum64(table, head->parts * sizeof(Part))))
        die("the table of parts is damaged");
    want = string;
    want_len = strlen(string);
    if (!want_len || strchr(string, '\n')) die("the string must be one line, not empty");

    uint64_t *may = malloc(head->words * 8 + 8);
    memset(may, 0xFF, head->words * 8);
    const uint64_t *sums = (const uint64_t *)(image + head->sums_off);
    const uint64_t *rows = (const uint64_t *)(image + head->rows_off);
    for (size_t i = 0; i + 3 <= want_len; i++) {
        uint32_t m = mark_of((const uint8_t *)string + i);
        const uint64_t *row = rows + m * head->words;
        /* a damaged row could hide a match: refuse rather than answer */
        if ((sum64(row, head->words * 8) ^ m) != sums[m]) die("the index is damaged");
        for (size_t w = 0; w < head->words; w++) may[w] &= row[w];
    }
    open_parts = malloc((head->parts + 1) * sizeof *open_parts);
    for (size_t p = 0; p < head->parts; p++)
        if (may[p / 64] >> (p % 64) & 1) open_parts[nopen++] = (uint32_t)p;
    found = calloc(nopen + 1, sizeof *found);
    pthread_t t[THREADS];
    size_t threads = nopen < THREADS ? (nopen > 1 ? nopen : 0) : THREADS;
    for (size_t i = 0; i < threads; i++) pthread_create(&t[i], NULL, searcher, NULL);
    if (!threads) searcher(NULL);
    for (size_t i = 0; i < threads; i++) pthread_join(t[i], NULL);
    size_t any = 0;
    for (size_t i = 0; i < nopen; i++) {
        fwrite(found[i].out, 1, found[i].len, stdout);
        any += found[i].len;
    }
    fprintf(stderr, "opened %zu of %llu parts\n", nopen, (unsigned long long)head->parts);
    return any ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc == 4 && !strcmp(argv[1], "pack")) return pack(argv[2], argv[3]);
    if (argc == 4 && !strcmp(argv[1], "find")) return find(argv[2], argv[3]);
    fprintf(stderr, "usage: zsearch pack DIR OUT.zs | zsearch find OUT.zs STRING\n");
    return 2;
}
