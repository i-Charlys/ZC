/* zcfs: a directory where a file is a rule over another file (see zcfs.py).
 *
 * An input is cut into blocks of whole lines, at places chosen by the content,
 * so that inserting bytes moves only the blocks around the insertion. A rule's
 * answer for a block is kept under the block's SHA-256, in a directory named
 * after the compiled rules. One FUSE thread; missing blocks are computed by
 * several. Linux, libfuse 3. */
#define FUSE_USE_VERSION 31
#define _GNU_SOURCE
#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <fuse.h>
#include <limits.h>
#include <openssl/sha.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>

#include "zcfs_print.h"
#include "zcfs_rule.h"

#define MIN_BLOCK (16 * 1024)
#define MAX_BLOCK (256 * 1024)
#define CUT_MASK 511u  /* a line in 512 ends a block, once it is long enough */
#define THREADS 4
#define MAX_RULES 60
#define ZCFS_PRINT 0 /* the built-in view `fingerprint`, not a ZC rule */

typedef struct {
    int64_t off, len;
    uint8_t hash[32];
    Print print;
} Block;

typedef struct Input {
    struct Input *next;
    char name[NAME_MAX + 1];
    Block *blocks;
    size_t count;
    int64_t size;
    struct timespec mtime, ctime; /* of the backing file when it was cut */
    ino_t ino;
    int64_t dirty_lo, dirty_hi;   /* written through us since then */
    uint64_t version;
    size_t fresh;                 /* first block no rule has answered yet */
} Input;

/* ---------------------------------------------------------------- counts */

typedef struct {
    char *key;
    uint32_t len;
    int64_t count;
} Slot;

typedef struct {
    Slot *slots;
    size_t cap, used;
} Table;

static uint64_t fnv(const void *p, size_t n) {
    const uint8_t *b = p;
    uint64_t h = 1469598103934665603u;
    while (n--) h = (h ^ *b++) * 1099511628211u;
    return h;
}

static void table_add(Table *t, const char *key, uint32_t len, int64_t count) {
    if (2 * t->used >= t->cap) {
        Table bigger = {calloc(t->cap ? 2 * t->cap : 1024, sizeof(Slot)), t->cap ? 2 * t->cap : 1024, 0};
        for (size_t i = 0; i < t->cap; i++) {
            if (!t->slots[i].key) continue;
            size_t j = fnv(t->slots[i].key, t->slots[i].len) & (bigger.cap - 1);
            while (bigger.slots[j].key) j = (j + 1) & (bigger.cap - 1);
            bigger.slots[j] = t->slots[i];
            bigger.used++;
        }
        free(t->slots);
        *t = bigger;
    }
    size_t i = fnv(key, len) & (t->cap - 1);
    while (t->slots[i].key && (t->slots[i].len != len || memcmp(t->slots[i].key, key, len)))
        i = (i + 1) & (t->cap - 1);
    if (!t->slots[i].key) {
        t->slots[i] = (Slot){memcpy(malloc(len), key, len), len, 0};
        t->used++;
    }
    t->slots[i].count += count;
}


static void table_free(Table *t) {
    for (size_t i = 0; i < t->cap; i++) free(t->slots[i].key);
    free(t->slots);
    memset(t, 0, sizeof *t);
}

/* ----------------------------------------------------------------- views */

/* One block's partial counts, as the cache stores them: [len][count][key]... */
typedef struct {
    uint8_t hash[32];
    uint8_t *data;
    size_t len;
} Part;

/* What one rule makes of one input. */
typedef struct View {
    struct View *next;
    const ZcfsRule *rule;
    Input *in;
    uint64_t version; /* of the input it was built from */
    int64_t size;
    int64_t *ends;    /* FILTER and MAP: where each block's output ends */
    Table total;      /* COUNT: over the blocks in `parts` */
    Part *parts;      /* sorted by hash */
    size_t nparts;
    char *text;       /* COUNT: the answer */
    uint64_t shown;   /* the state of the input when last opened */
} View;

/* Written so much at the end of a file, its blocks are answered at once. */
#define EARLY (8 * 1024 * 1024)

static ZcfsRule rules[MAX_RULES + 2];
static uint64_t powers[33]; /* of the store's secret */
/* Bytes each rule has been given and has answered: what is worth preparing. */
static uint64_t rule_in[MAX_RULES + 1], rule_out[MAX_RULES + 1];
static char store[PATH_MAX], identity[64];
static Input *inputs;
static View *views;
static uint64_t computed, reused, hashed_bytes;
static int64_t cache_bytes, cache_limit = (int64_t)4096 << 20;

/* ---------------------------------------------------------------- blocks */

static void in_path(char *out, const char *name) { snprintf(out, PATH_MAX, "%s/in/%s", store, name); }

static Input *input_get(const char *name) {
    for (Input *i = inputs; i; i = i->next)
        if (!strcmp(i->name, name)) return i;
    Input *i = calloc(1, sizeof *i);
    snprintf(i->name, sizeof i->name, "%s", name);
    i->size = -1;
    i->dirty_lo = INT64_MAX;
    i->next = inputs;
    return inputs = i;
}

static void touched(const char *name, int64_t lo, int64_t hi) {
    Input *i = input_get(name);
    if (lo < i->dirty_lo) i->dirty_lo = lo;
    if (hi > i->dirty_hi) i->dirty_hi = hi;
}

static int64_t read_full(int fd, uint8_t *buf, int64_t n, int64_t off) {
    int64_t got = 0;
    while (got < n) {
        ssize_t r = pread(fd, buf + got, (size_t)(n - got), off + got);
        if (r <= 0) break;
        got += r;
    }
    return got;
}

/* Length of the block that starts at p, out of n bytes available. */
static int64_t cut(const uint8_t *p, int64_t n, int at_end) {
    int64_t pos = MIN_BLOCK;
    while (pos < n && pos < MAX_BLOCK) {
        const uint8_t *nl = memchr(p + pos, '\n', (size_t)((n < MAX_BLOCK ? n : MAX_BLOCK) - pos));
        if (!nl) break;
        int64_t end = nl - p + 1;
        uint64_t h = 0, word;
        for (int back = 8; back <= 32; back += 8) {
            memcpy(&word, p + end - back, 8);
            h = (h ^ word) * 0x9E3779B97F4A7C15u;
        }
        if (((h >> 40) & CUT_MASK) == 0) return end;
        pos = end;
    }
    if (n >= MAX_BLOCK) {
        /* No chosen place: end after the last whole line. A line longer than
         * a block is never cut: a rule must see all of it. */
        const uint8_t *nl = memrchr(p + MIN_BLOCK, '\n', MAX_BLOCK - MIN_BLOCK);
        if (!nl) nl = memchr(p + MAX_BLOCK, '\n', (size_t)(n - MAX_BLOCK));
        if (nl) return nl - p + 1;
    }
    return at_end ? n : 0;
}

static void in_parallel(void *(*work)(void *), void *job, size_t items) {
    pthread_t threads[THREADS];
    int n = items < 2 ? 0 : THREADS;
    for (int i = 0; i < n; i++) pthread_create(&threads[i], NULL, work, job);
    if (!n) work(job);
    for (int i = 0; i < n; i++) pthread_join(threads[i], NULL);
}

typedef struct {
    int fd;
    Block *blocks;
    size_t next, end;
    int failed;
} Hashing;

static void *hasher(void *arg) {
    Hashing *job = arg;
    uint8_t *buf = NULL;
    for (;;) {
        size_t i = __atomic_fetch_add(&job->next, 1, __ATOMIC_RELAXED);
        if (i >= job->end) break;
        Block *b = &job->blocks[i];
        buf = realloc(buf, (size_t)b->len);
        if (read_full(job->fd, buf, b->len, b->off) != b->len) {
            job->failed = 1;
            break;
        }
        SHA256(buf, (size_t)b->len, b->hash);
        b->print = print_of(buf, (size_t)b->len, powers);
    }
    free(buf);
    return NULL;
}

/* Cut and hash again what has changed since the input was last looked at. */
static int refresh(Input *in) {
    char path[PATH_MAX];
    struct stat st;
    in_path(path, in->name);
    if (stat(path, &st)) return -ENOENT;
    int same = in->size == st.st_size && in->ino == st.st_ino && !memcmp(&in->mtime, &st.st_mtim, sizeof in->mtime)
               && !memcmp(&in->ctime, &st.st_ctim, sizeof in->ctime);
    int written = in->dirty_lo != INT64_MAX;
    if (same && !written) return 0;
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -errno;

    /* Blocks before the first change stay. Without a record of the change
     * (the file was altered behind our back), none do. */
    size_t keep = 0;
    int64_t lo = written ? in->dirty_lo : 0;
    if (in->size >= 0 && lo > in->size) lo = in->size;
    if (in->size >= 0 && st.st_size < in->size && lo > st.st_size) lo = st.st_size;
    while (keep + 1 < in->count && in->blocks[keep].off + in->blocks[keep].len < lo) keep++;
    size_t cap = (size_t)(st.st_size / MIN_BLOCK) + 2 + keep, count = keep, old = keep;
    Block *blocks = malloc(cap * sizeof *blocks);
    if (keep) memcpy(blocks, in->blocks, keep * sizeof *blocks);
    int64_t pos = keep < in->count ? in->blocks[keep].off : 0;
    size_t fresh_end = keep; /* blocks[keep..fresh_end) are new */
    int64_t room = 4 * MAX_BLOCK, have = 0, at = 0; /* buf[at..have] is the file from pos */
    uint8_t *buf = malloc((size_t)room);
    while (pos < st.st_size) {
        /* Past the last change, an old block boundary ends the work. */
        if (written && st.st_size == in->size && pos >= in->dirty_hi) {
            while (old < in->count && in->blocks[old].off < pos) old++;
            if (old < in->count && in->blocks[old].off == pos) {
                memcpy(blocks + count, in->blocks + old, (in->count - old) * sizeof *blocks);
                count += in->count - old;
                break;
            }
        }
        if (have - at < MAX_BLOCK && pos + (have - at) < st.st_size) {
            memmove(buf, buf + at, (size_t)(have - at));
            have -= at;
            at = 0;
            have += read_full(fd, buf + have, room - have, pos + have);
        }
        int64_t len = cut(buf + at, have - at, pos + (have - at) >= st.st_size);
        while (len == 0) { /* a long line: read on until it ends */
            memmove(buf, buf + at, (size_t)(have - at));
            have -= at;
            at = 0;
            if (have == room) buf = realloc(buf, (size_t)(room *= 2));
            int64_t more = read_full(fd, buf + have, room - have, pos + have);
            have += more;
            len = cut(buf, have, more == 0 || pos + have >= st.st_size);
            if (more == 0) break;
        }
        if (len <= 0) break; /* the file shrank under us */
        blocks[count].off = pos;
        blocks[count].len = len;
        hashed_bytes += (uint64_t)len;
        count++;
        fresh_end = count;
        pos += len;
        at += len;
    }
    free(buf);
    Hashing job = {fd, blocks, keep, fresh_end, 0};
    in_parallel(hasher, &job, fresh_end - keep);
    close(fd);
    if (job.failed) { /* cut short while we were looking: look again next time */
        free(blocks);
        return -EIO;
    }
    if (keep < in->fresh) in->fresh = keep;
    free(in->blocks);
    in->blocks = blocks;
    in->count = count;
    in->size = st.st_size;
    in->ino = st.st_ino;
    in->mtime = st.st_mtim;
    in->ctime = st.st_ctim;
    in->dirty_lo = INT64_MAX;
    in->dirty_hi = 0;
    in->version++;
    return 0;
}

/* ------------------------------------------------------- cached answers */

static void cache_path(char *out, const ZcfsRule *r, const uint8_t *hash) {
    char hex[65];
    for (int i = 0; i < 32; i++) sprintf(hex + 2 * i, "%02x", hash[i]);
    snprintf(out, PATH_MAX, "%s/cache/%s/%s-%s", store, identity, r->name, hex);
}

/* Run the rule on one block of whole lines. Returns a malloc'd answer. */
static uint8_t *apply(const ZcfsRule *r, const uint8_t *in, int64_t n, size_t *out_len) {
    if (r->kind == ZCFS_MAP) {
        int64_t cap = 2 * n + 4096;
        uint8_t *out = malloc((size_t)cap);
        int64_t len = r->fn(in, n, out, cap);
        *out_len = len < 0 || len > cap ? 0 : (size_t)len;
        return out;
    }
    uint8_t *out = r->kind == ZCFS_FILTER ? malloc((size_t)n + 1) : NULL;
    size_t len = 0;
    Table part = {0};
    for (int64_t at = 0; at < n;) {
        const uint8_t *nl = memchr(in + at, '\n', (size_t)(n - at));
        int64_t line = nl ? nl - (in + at) : n - at;
        if (r->kind == ZCFS_FILTER) {
            if (r->fn(in + at, line, NULL, 0)) {
                memcpy(out + len, in + at, (size_t)(line + (nl != NULL)));
                len += (size_t)(line + (nl != NULL));
            }
        } else {
            const uint8_t *key = NULL;
            int64_t k = r->fn(in + at, line, (uint8_t *)&key, 0);
            if (k > 0) table_add(&part, (const char *)key, (uint32_t)k, 1);
        }
        at += line + 1;
    }
    if (r->kind == ZCFS_COUNT) {
        for (size_t i = 0; i < part.cap; i++)
            if (part.slots[i].key) len += 12 + part.slots[i].len;
        out = malloc(len ? len : 1);
        size_t w = 0;
        for (size_t i = 0; i < part.cap; i++) {
            if (!part.slots[i].key) continue;
            memcpy(out + w, &part.slots[i].len, 4);
            memcpy(out + w + 4, &part.slots[i].count, 8);
            memcpy(out + w + 12, part.slots[i].key, part.slots[i].len);
            w += 12 + part.slots[i].len;
        }
        table_free(&part);
    }
    *out_len = len;
    return out;
}

/* Compute the answer for a block and keep it. Safe to call from any thread.
 * NULL when the input no longer holds the bytes the block was named after. */
static uint8_t *compute(const ZcfsRule *r, const Input *in, const Block *b, size_t *out_len) {
    char path[PATH_MAX], tmp[PATH_MAX + 32];
    in_path(path, in->name);
    uint8_t *buf = malloc((size_t)b->len), check[32];
    int fd = open(path, O_RDONLY);
    int ok = fd >= 0 && read_full(fd, buf, b->len, b->off) == b->len;
    if (fd >= 0) close(fd);
    if (ok) ok = !memcmp(SHA256(buf, (size_t)b->len, check), b->hash, 32);
    uint8_t *out = ok ? apply(r, buf, b->len, out_len) : NULL;
    free(buf);
    if (!out) return NULL;
    cache_path(path, r, b->hash);
    snprintf(tmp, sizeof tmp, "%s.%lx", path, (unsigned long)pthread_self());
    fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    ptrdiff_t n = r - rules;
    __atomic_add_fetch(&rule_in[n], (uint64_t)b->len, __ATOMIC_RELAXED);
    __atomic_add_fetch(&rule_out[n], (uint64_t)*out_len, __ATOMIC_RELAXED);
    if (fd >= 0) {
        int whole = write(fd, out, *out_len) == (ssize_t)*out_len;
        close(fd);
        if (!whole || rename(tmp, path)) unlink(tmp);
        else __atomic_add_fetch(&cache_bytes, (int64_t)*out_len, __ATOMIC_RELAXED);
    }
    __atomic_add_fetch(&computed, 1, __ATOMIC_RELAXED);
    return out;
}

static uint8_t *answer(const ZcfsRule *r, const Input *in, const Block *b, size_t *out_len) {
    char path[PATH_MAX];
    struct stat st;
    cache_path(path, r, b->hash);
    int fd = open(path, O_RDONLY);
    if (fd >= 0 && !fstat(fd, &st)) {
        uint8_t *out = malloc(st.st_size ? (size_t)st.st_size : 1);
        int64_t got = read_full(fd, out, st.st_size, 0);
        close(fd);
        if (got == st.st_size) {
            *out_len = (size_t)got;
            reused++;
            return out;
        }
        free(out);
    }
    return compute(r, in, b, out_len);
}

typedef struct {
    char name[NAME_MAX + 1];
    struct timespec used;
    int64_t size;
} Entry;

static int older(const void *a, const void *b) {
    const struct timespec *x = &((const Entry *)a)->used, *y = &((const Entry *)b)->used;
    if (x->tv_sec != y->tv_sec) return x->tv_sec < y->tv_sec ? -1 : 1;
    return x->tv_nsec < y->tv_nsec ? -1 : x->tv_nsec > y->tv_nsec;
}

/* Count what the cache holds and, over the limit, drop the oldest answers
 * until three quarters of it are used. A dropped answer is computed again. */
static void bound_cache(void) {
    char dir[PATH_MAX];
    snprintf(dir, sizeof dir, "%s/cache/%s", store, identity);
    DIR *d = opendir(dir);
    if (!d) return;
    Entry *all = NULL;
    size_t n = 0, cap = 0;
    int64_t total = 0;
    for (struct dirent *e; (e = readdir(d));) {
        struct stat st;
        if (e->d_name[0] == '.' || fstatat(dirfd(d), e->d_name, &st, 0)) continue;
        if (n == cap) all = realloc(all, (cap = cap ? 2 * cap : 1024) * sizeof *all);
        snprintf(all[n].name, sizeof all[n].name, "%s", e->d_name);
        all[n].used = st.st_mtim;
        total += all[n++].size = st.st_size;
    }
    if (total > cache_limit) {
        qsort(all, n, sizeof *all, older);
        for (size_t i = 0; i < n && total > cache_limit / 4 * 3; i++)
            if (!unlinkat(dirfd(d), all[i].name, 0)) total -= all[i].size;
    }
    closedir(d);
    free(all);
    cache_bytes = total;
}

typedef struct {
    const ZcfsRule *rule;
    const Input *in;
    size_t next;
} Job;

static void *worker(void *arg) {
    Job *job = arg;
    for (;;) {
        size_t i = __atomic_fetch_add(&job->next, 1, __ATOMIC_RELAXED);
        if (i >= job->in->count) return NULL;
        char path[PATH_MAX];
        cache_path(path, job->rule, job->in->blocks[i].hash);
        if (access(path, F_OK) == 0) continue;
        size_t len;
        free(compute(job->rule, job->in, &job->in->blocks[i], &len));
    }
}

/* Answer the blocks from `from` on that the cache does not have, in parallel. */
static void answer_all(const ZcfsRule *r, const Input *in, size_t from) {
    Job job = {r, in, from};
    in_parallel(worker, &job, in->count - from);
}

/* Do the rules' work on what has arrived, before anyone asks. */
static void ahead(Input *in) {
    if (refresh(in)) return;
    /* Only answers much smaller than their input are worth storing unasked. */
    for (const ZcfsRule *r = rules; r->name; r++)
        if (r->kind != ZCFS_BYTE && r->kind != ZCFS_PRINT && rule_out[r - rules] * 4 <= rule_in[r - rules])
            answer_all(r, in, in->fresh);
    in->fresh = in->count;
    if (cache_bytes > cache_limit) bound_cache();
}

static int by_hash(const void *a, const void *b) { return memcmp(a, b, 32); }

static void add_part(Table *t, const Part *p, int sign) {
    for (size_t at = 0; at + 12 <= p->len;) {
        uint32_t len;
        int64_t count;
        memcpy(&len, p->data + at, 4);
        memcpy(&count, p->data + at + 4, 8);
        if (len > p->len - at - 12) break;
        table_add(t, (const char *)p->data + at + 12, len, sign * count);
        at += 12 + len;
    }
}

static int larger(const Slot *a, const Slot *b) {
    if (a->count != b->count) return a->count > b->count;
    int c = memcmp(a->key, b->key, a->len < b->len ? a->len : b->len);
    return c ? c < 0 : a->len < b->len;
}

static void print_top(View *v) {
    const Slot *top[10];
    int n = 0;
    for (size_t i = 0; i < v->total.cap; i++) {
        const Slot *s = &v->total.slots[i];
        if (!s->key || s->count <= 0 || (n == 10 && !larger(s, top[9]))) continue;
        int k = n < 10 ? n++ : 9;
        while (k > 0 && larger(s, top[k - 1])) top[k] = top[k - 1], k--;
        top[k] = s;
    }
    size_t cap = 1;
    for (int i = 0; i < n; i++) cap += top[i]->len + 32;
    free(v->text);
    v->text = malloc(cap);
    size_t w = 0;
    for (int i = 0; i < n; i++) {
        w += (size_t)sprintf(v->text + w, "%lld ", (long long)top[i]->count);
        memcpy(v->text + w, top[i]->key, top[i]->len); /* a key may hold any byte */
        w += top[i]->len;
        v->text[w++] = '\n';
    }
    v->size = (int64_t)w;
}

/* Bring a view up to date with its input. */
static int build(View *v) {
    int err = refresh(v->in);
    if (err) return err;
    if (v->version == v->in->version) return 0;
    const Input *in = v->in;
    if (v->rule->kind == ZCFS_PRINT) {
        Print all = {0, 1};
        for (size_t i = 0; i < in->count; i++) all = print_join(all, in->blocks[i].print);
        free(v->text);
        v->text = malloc(64);
        v->size = sprintf(v->text, "%016llx %lld\n", (unsigned long long)all.b, (long long)in->size);
        v->version = in->version;
        return 0;
    }
    answer_all(v->rule, in, 0);

    if (v->rule->kind != ZCFS_COUNT) {
        v->ends = realloc(v->ends, (in->count + 1) * sizeof *v->ends);
        int64_t end = 0;
        for (size_t i = 0; i < in->count; i++) {
            char path[PATH_MAX];
            struct stat st;
            cache_path(path, v->rule, in->blocks[i].hash);
            if (stat(path, &st)) return -EIO;
            v->ends[i] = end += st.st_size;
        }
        v->size = end;
    } else {
        /* Take away the blocks that are gone, add the new ones. */
        Part *want = calloc(in->count + 1, sizeof *want);
        for (size_t i = 0; i < in->count; i++) {
            memcpy(want[i].hash, in->blocks[i].hash, 32);
            want[i].len = i; /* the block it came from, until loaded */
        }
        qsort(want, in->count, sizeof *want, by_hash);
        size_t o = 0;
        for (size_t i = 0; i < in->count; i++) {
            while (o < v->nparts && memcmp(v->parts[o].hash, want[i].hash, 32) < 0) {
                add_part(&v->total, &v->parts[o], -1);
                free(v->parts[o++].data);
            }
            if (o < v->nparts && !memcmp(v->parts[o].hash, want[i].hash, 32)) {
                want[i] = v->parts[o++];
            } else {
                size_t block = want[i].len;
                want[i].data = answer(v->rule, in, &in->blocks[block], &want[i].len);
                if (!want[i].data) { /* the input changed under us: start over */
                    for (size_t k = 0; k < i; k++) free(want[k].data);
                    for (; o < v->nparts; o++) free(v->parts[o].data);
                    free(want);
                    free(v->parts);
                    v->parts = NULL;
                    v->nparts = 0;
                    table_free(&v->total);
                    v->version = 0;
                    v->in->size = -1;
                    return -EIO;
                }
                add_part(&v->total, &want[i], 1);
            }
        }
        for (; o < v->nparts; o++) {
            add_part(&v->total, &v->parts[o], -1);
            free(v->parts[o].data);
        }
        free(v->parts);
        v->parts = want;
        v->nparts = in->count;
        print_top(v);
    }
    v->version = in->version;
    if (cache_bytes > cache_limit) bound_cache();
    return 0;
}

static int64_t view_read(View *v, char *dst, int64_t size, int64_t off) {
    if (off >= v->size) return 0;
    if (size > v->size - off) size = v->size - off;
    if (v->rule->kind == ZCFS_COUNT || v->rule->kind == ZCFS_PRINT) {
        memcpy(dst, v->text + off, (size_t)size);
        return size;
    }
    size_t lo = 0, hi = v->in->count;
    while (lo < hi) { /* the first block whose output ends after off */
        size_t mid = (lo + hi) / 2;
        if (v->ends[mid] > off) hi = mid;
        else lo = mid + 1;
    }
    int64_t done = 0;
    for (size_t i = lo; done < size && i < v->in->count; i++) {
        int64_t start = i ? v->ends[i - 1] : 0;
        int64_t from = off + done - start, want = v->ends[i] - start - from;
        if (want <= 0) continue;
        if (want > size - done) want = size - done;
        char path[PATH_MAX];
        cache_path(path, v->rule, v->in->blocks[i].hash);
        int fd = open(path, O_RDONLY);
        if (fd < 0) { /* evicted: compute it again */
            size_t len;
            free(compute(v->rule, v->in, &v->in->blocks[i], &len));
            fd = open(path, O_RDONLY);
        }
        if (fd < 0) return -EIO;
        int64_t got = read_full(fd, (uint8_t *)dst + done, want, from);
        close(fd);
        if (got != want) return -EIO;
        done += got;
    }
    return done;
}

/* ------------------------------------------------------------------ FUSE */

/* "/in/NAME" or "/RULE/NAME". Returns the part count, or -1. */
static int split(const char *path, const ZcfsRule **rule, const char **name) {
    *rule = NULL;
    *name = NULL;
    if (!strcmp(path, "/")) return 0;
    const char *slash = strchr(path + 1, '/');
    size_t n = slash ? (size_t)(slash - path - 1) : strlen(path + 1);
    int is_in = n == 2 && !memcmp(path + 1, "in", 2);
    for (const ZcfsRule *r = rules; !is_in && r->name; r++)
        if (strlen(r->name) == n && !memcmp(path + 1, r->name, n)) *rule = r;
    if (!is_in && !*rule) return -1;
    if (!slash) return 1;
    *name = slash + 1;
    return strchr(*name, '/') || strlen(*name) > NAME_MAX ? -1 : 2;
}

static int view_open(const ZcfsRule *r, const char *name, View **out) {
    char path[PATH_MAX];
    struct stat st;
    in_path(path, name);
    if (stat(path, &st) || !S_ISREG(st.st_mode)) return -ENOENT;
    Input *in = input_get(name);
    View *v = views;
    while (v && (v->rule != r || v->in != in)) v = v->next;
    if (!v) {
        v = calloc(1, sizeof *v);
        v->rule = r;
        v->in = in;
        v->next = views;
        views = v;
    }
    *out = v;
    return r->kind == ZCFS_BYTE ? 0 : build(v);
}

static int fs_getattr(const char *path, struct stat *st, struct fuse_file_info *fi) {
    (void)fi;
    const ZcfsRule *r;
    const char *name;
    int n = split(path, &r, &name);
    char back[PATH_MAX];
    if (n < 0) return -ENOENT;
    if (n < 2) {
        memset(st, 0, sizeof *st);
        st->st_mode = S_IFDIR | 0700;
        st->st_nlink = 2;
        st->st_uid = getuid();
        st->st_gid = getgid();
        return 0;
    }
    in_path(back, name);
    if (stat(back, st)) return -errno;
    if (r) {
        View *v;
        int err = view_open(r, name, &v);
        if (err) return err;
        if (r->kind != ZCFS_BYTE) st->st_size = v->size; /* else: the input's */
        st->st_blocks = (st->st_size + 511) / 512;
        st->st_mode &= ~0222u; /* derived: read only, never more open than its input */
    }
    return 0;
}

static int fs_readdir(const char *path, void *buf, fuse_fill_dir_t fill, off_t off, struct fuse_file_info *fi,
                      enum fuse_readdir_flags flags) {
    (void)off, (void)fi, (void)flags;
    const ZcfsRule *r;
    const char *name;
    int n = split(path, &r, &name);
    if (n < 0 || n > 1) return -ENOENT;
    fill(buf, ".", NULL, 0, 0);
    fill(buf, "..", NULL, 0, 0);
    if (n == 0) {
        fill(buf, "in", NULL, 0, 0);
        for (const ZcfsRule *x = rules; x->name; x++) fill(buf, x->name, NULL, 0, 0);
        return 0;
    }
    char dir[PATH_MAX];
    snprintf(dir, sizeof dir, "%s/in", store);
    DIR *d = opendir(dir);
    if (!d) return -errno;
    for (struct dirent *e; (e = readdir(d));)
        if (e->d_name[0] != '.') fill(buf, e->d_name, NULL, 0, 0);
    closedir(d);
    return 0;
}

static int fs_open(const char *path, struct fuse_file_info *fi) {
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) != 2) return -EISDIR;
    if (r) {
        if ((fi->flags & O_ACCMODE) != O_RDONLY) return -EACCES;
        View *v;
        int err = view_open(r, name, &v);
        if (err) return err;
        fi->fh = (uint64_t)(uintptr_t)v;
        /* Same input as last time: Linux may serve its own cached pages,
         * without asking us. */
        char back[PATH_MAX];
        struct stat st;
        in_path(back, name);
        if (stat(back, &st)) return -errno;
        int64_t state[6] = {st.st_ino, st.st_size, st.st_mtim.tv_sec, st.st_mtim.tv_nsec,
                            st.st_ctim.tv_sec, st.st_ctim.tv_nsec};
        uint64_t now = fnv(state, sizeof state) | 1;
        fi->keep_cache = v->shown == now;
        v->shown = now;
        return 0;
    }
    char back[PATH_MAX];
    in_path(back, name);
    int fd = open(back, fi->flags);
    if (fd < 0) return -errno;
    if (fi->flags & O_TRUNC) touched(name, 0, 0);
    fi->fh = (uint64_t)fd;
    return 0;
}

static int fs_create(const char *path, mode_t mode, struct fuse_file_info *fi) {
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) != 2 || r) return -EACCES;
    char back[PATH_MAX];
    in_path(back, name);
    int fd = open(back, fi->flags | O_CREAT, mode);
    if (fd < 0) return -errno;
    touched(name, 0, 0);
    fi->fh = (uint64_t)fd;
    return 0;
}

static int fs_read(const char *path, char *buf, size_t size, off_t off, struct fuse_file_info *fi) {
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) != 2) return -EISDIR;
    if (r) {
        View *v = (View *)(uintptr_t)fi->fh;
        if (r->kind == ZCFS_BYTE) {
            char back[PATH_MAX];
            in_path(back, name);
            int fd = open(back, O_RDONLY);
            if (fd < 0) return -errno;
            uint8_t *raw = malloc(size ? size : 1);
            int64_t n = read_full(fd, raw, (int64_t)size, off);
            close(fd);
            r->fn(raw, n, (uint8_t *)buf, n);
            free(raw);
            return (int)n;
        }
        int err = build(v);
        return err ? err : (int)view_read(v, buf, (int64_t)size, off);
    }
    ssize_t n = pread((int)fi->fh, buf, size, off);
    return n < 0 ? -errno : (int)n;
}

static int fs_write(const char *path, const char *buf, size_t size, off_t off, struct fuse_file_info *fi) {
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) != 2 || r) return -EACCES;
    struct stat st;
    if (fstat((int)fi->fh, &st)) return -errno;
    if (fi->flags & O_APPEND) off = st.st_size;
    ssize_t n = pwrite((int)fi->fh, buf, size, off);
    if (n < 0) return -errno;
    touched(name, off < st.st_size ? off : st.st_size, off + n);
    Input *in = input_get(name);
    if (in->dirty_lo >= (in->size > 0 ? in->size : 0) && in->dirty_hi - in->dirty_lo >= EARLY) ahead(in);
    return (int)n;
}

static int fs_truncate(const char *path, off_t size, struct fuse_file_info *fi) {
    (void)fi;
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) != 2 || r) return -EACCES;
    char back[PATH_MAX];
    in_path(back, name);
    if (truncate(back, size)) return -errno;
    touched(name, size, size);
    return 0;
}

static int fs_release(const char *path, struct fuse_file_info *fi) {
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) == 2 && !r) {
        close((int)fi->fh);
        Input *in = input_get(name);
        if (in->dirty_lo != INT64_MAX) ahead(in); /* written: get the answers ready */
    }
    return 0;
}

static int fs_unlink(const char *path) {
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) != 2 || r) return -EACCES;
    char back[PATH_MAX];
    in_path(back, name);
    return unlink(back) ? -errno : 0;
}

static int fs_rename(const char *from, const char *to, unsigned flags) {
    const ZcfsRule *r, *r2;
    const char *a, *b;
    if (flags || split(from, &r, &a) != 2 || split(to, &r2, &b) != 2 || r || r2) return -EACCES;
    char x[PATH_MAX], y[PATH_MAX];
    in_path(x, a);
    in_path(y, b);
    if (rename(x, y)) return -errno;
    input_get(b)->size = -1; /* another file now: look at all of it */
    return 0;
}

static int fs_utimens(const char *path, const struct timespec tv[2], struct fuse_file_info *fi) {
    (void)fi;
    const ZcfsRule *r;
    const char *name;
    if (split(path, &r, &name) != 2 || r) return -EACCES;
    char back[PATH_MAX];
    in_path(back, name);
    return utimensat(AT_FDCWD, back, tv, 0) ? -errno : 0;
}

static void *fs_init(struct fuse_conn_info *conn, struct fuse_config *cfg) {
    (void)conn;
    cfg->attr_timeout = 0; /* a size changes when its input does */
    cfg->entry_timeout = 0;
    return NULL;
}

static void report(void) {
    char path[PATH_MAX];
    snprintf(path, sizeof path, "%s/last-run.txt", store);
    FILE *f = fopen(path, "w");
    if (!f) return;
    fprintf(f, "blocks computed %llu, reused %llu, bytes hashed %llu\n", (unsigned long long)computed,
            (unsigned long long)reused, (unsigned long long)hashed_bytes);
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc != 5) return fprintf(stderr, "usage: zcfsd rules.so store identity mountpoint\n"), 2;
    void *lib = dlopen(argv[1], RTLD_NOW);
    if (!lib) return fprintf(stderr, "zcfs: %s\n", dlerror()), 1;
    const ZcfsRule *loaded = dlsym(lib, "zcfs_rules");
    if (!loaded) return fprintf(stderr, "zcfs: no rules in %s\n", argv[1]), 1;
    int nrules = 0;
    for (; loaded[nrules].name; nrules++) {
        if (nrules == MAX_RULES) return fprintf(stderr, "zcfs: too many rules\n"), 1;
        rules[nrules] = loaded[nrules];
    }
    rules[nrules] = (ZcfsRule){"fingerprint", ZCFS_PRINT, NULL};
    snprintf(store, sizeof store, "%s", argv[2]);
    snprintf(identity, sizeof identity, "%s", argv[3]);
    const char *mb = getenv("ZCFS_CACHE_MB");
    if (mb && atoll(mb) > 0) cache_limit = (int64_t)atoll(mb) << 20;
    bound_cache();
    /* The fingerprint's r: drawn once for this store, never shown. */
    char secret[PATH_MAX];
    snprintf(secret, sizeof secret, "%s/secret", store);
    uint64_t r = 0;
    int fd = open(secret, O_RDONLY);
    if (fd < 0 || read(fd, &r, sizeof r) != sizeof r) {
        if (fd >= 0) close(fd);
        int random = open("/dev/urandom", O_RDONLY);
        if (random < 0 || read(random, &r, sizeof r) != sizeof r) return fprintf(stderr, "zcfs: no randomness\n"), 1;
        close(random);
        r = r % (PRINT_P - 2) + 2;
        fd = open(secret, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd < 0 || write(fd, &r, sizeof r) != sizeof r) return fprintf(stderr, "zcfs: cannot keep the secret\n"), 1;
    }
    close(fd);
    print_powers(powers, r);
    static const struct fuse_operations ops = {
        .init = fs_init, .getattr = fs_getattr, .readdir = fs_readdir, .open = fs_open,
        .create = fs_create, .read = fs_read, .write = fs_write, .truncate = fs_truncate,
        .release = fs_release, .unlink = fs_unlink, .rename = fs_rename, .utimens = fs_utimens,
    };
    char *args[] = {argv[0], "-f", "-s", argv[4], NULL};
    int rc = fuse_main(4, args, &ops, NULL);
    report();
    return rc;
}
