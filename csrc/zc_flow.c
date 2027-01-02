/*
 * zc_flow.c — a file or a folder read with several requests in flight, handed over in
 * order, whole lines at a time, behind std/flow. Zero heap.
 *
 * Reader threads open, read and close ahead of the program, into a ring of slots; the
 * program takes the bytes in the order they have in the file (names in order for a
 * folder), so any loop gives the answer a single read() pass would give.
 * A file that is not, at each read, the one that was opened (inode, size, mtime, ctime)
 * is an error, never data.
 *
 * A program that does not care which file comes first may ask for the files of a folder
 * by inode number: often the order they were made in, and so the order the disk holds
 * them, at no cost to find out. What is read and checked does not depend on it.
 *
 * zc_flow_sum is what the compiler makes of a loop that only adds up: each reader runs
 * the loop's body on the lines it has just read, and the program's thread does the lines
 * the slots' edges cut.
 *
 * shortcut: Linux only (getdents64). Add macOS when something needs it.
 */
#ifndef __linux__
#error "std/flow needs Linux"
#endif
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define READERS 32u              /* at once, for a folder to begin with: small files are mostly waiting */
#define MOST 128u                /* at once for a folder, when more keeps paying */
#define SLOTS (2u * MOST)        /* the furthest ahead */
#ifndef AHEAD /* chrono.c sets these three to compare */
#define AHEAD 64u                /* how far ahead with READERS or fewer */
#endif
#ifndef SPLIT
#define SPLIT 1                  /* around memory, a group's files go to different readers */
#endif
#define PIECES 8u                /* at once, for one file from the disk: each is 2 MiB */
#define SLOT (2u << 20)          /* bytes one reader brings at a time */
#define PAGE 4096u
#define SUM_SLOT (1u << 19)      /* the same when the readers also compute: the ring then stays
                                  * small, and a piece is still in the cache when it is used */
#ifndef GROUP
#define GROUP (1u << 18)         /* small files are taken together up to this */
#endif
#define GROUP_FILES 256u         /* or this many: room for one added newline each */
#define CARRY (1u << 20)         /* the longest line */
#define MAX_FILES (1u << 20)     /* shortcut: a million files, more is -E2BIG */
#define NAMES (64u << 20)        /* their names */

/* the slots, the carried line, and a buffer for each reader; only what is used is touched */
#define RING ((size_t)SLOTS * (SLOT + PAGE) + CARRY + SLOT + (size_t)MOST * (SUM_SLOT + PAGE))

typedef struct {
    uint64_t ino, size, msec, mnsec, csec, cnsec;
    uint32_t name;
} File;

#define SUMS 8u                  /* most numbers a rule run by the readers can add up */

/* Adds what it finds in these whole lines to acc. */
typedef void Rule(const uint8_t *lines, uint32_t n, uint64_t *acc);

typedef struct {
    uint32_t first, files; /* files first..first+files, or one piece of file `first` */
    uint64_t off;
    uint32_t len;
} Unit;

typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t room, ready;
    pthread_t thread[MOST];
    uint32_t threads, target, active, stop;
    int32_t error;
    int dir; /* the folder's descriptor, or AT_FDCWD */
    bool direct; /* read from the disk, around memory: one file that is not in it */
    bool folder;
    File *files;
    Unit *units;
    char *names;
    uint32_t nfiles, nunits, names_len;
    size_t table;
    uint8_t *ring, *carry;
    uint32_t slot, stride; /* bytes a reader brings at a time; a slot in the ring, with room
                            * for the added newlines, aligned */
    uint32_t got[SLOTS];  /* bytes in the slot */
    /* which buffer of the ring a slot has: the one freed last is taken first, so no
     * more of the ring is touched, and kept in the caches, than is in use */
    uint16_t buf[SLOTS], spare[SLOTS];
    uint32_t spares;
    uint32_t full[SLOTS]; /* unit + 1 once the slot holds it */
    uint32_t next, done;  /* units handed to readers, and consumed */
    uint32_t pos, carried;
    /* how many readers pay off */
    uint64_t window_bytes;
    double window_start, waited, best;
    uint32_t losses, probe; /* probe: where the search for more readers is, see measure */
    double before;          /* the rate with half as many */
    double cpu_start;       /* the process's time on the cores when the window began */
    size_t map;
    uint8_t *own; /* zc_flow_sum: a buffer for each reader, used again and again */
    /* `split`: readers take a group's files one by one, so that the reads in flight are
     * of neighbouring files; `file`..`file_end` of the last unit opened are still to take,
     * the next one `file_at` bytes into its slot */
    bool split;
    uint32_t file, file_end, file_at, left[SLOTS];
    uint32_t owners;
    /* zc_flow_sum: the rule the readers run themselves, and what each slot gave */
    Rule *rule;
    uint32_t limit; /* a longer line is an error */
    struct {
        uint64_t sums[SUMS];
        uint32_t head, tail; /* the whole lines the rule ran on: bytes head..tail */
        bool ran, long_line;
        Rule *rule;   /* what the unit's readers run, fixed when it is first taken */
        uint32_t own; /* bytes the rule ran on that are not in the slot */
    } part[SLOTS];
} Flow;

static double seconds_on(clockid_t clock) {
    struct timespec t;
    clock_gettime(clock, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static double seconds(void) { return seconds_on(CLOCK_MONOTONIC); }

static long cores(void) { /* the ones this process may use */
    cpu_set_t set;
    return sched_getaffinity(0, sizeof set, &set) ? sysconf(_SC_NPROCESSORS_ONLN) : CPU_COUNT(&set);
}

static void *reserve(size_t n) {
    void *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}

static bool unchanged(const File *f, const struct stat *s) {
    return f->ino == (uint64_t)s->st_ino && f->size == (uint64_t)s->st_size && f->msec == (uint64_t)s->st_mtim.tv_sec &&
           f->mnsec == (uint64_t)s->st_mtim.tv_nsec && f->csec == (uint64_t)s->st_ctim.tv_sec &&
           f->cnsec == (uint64_t)s->st_ctim.tv_nsec;
}

/* `len` bytes of file `f` at `off`, all of them and of the file that was opened, or -errno. */
static int32_t take(const Flow *w, const File *f, uint64_t off, uint8_t *out, uint32_t len) {
    struct stat s;
    uint32_t ask = w->direct ? (len + PAGE - 1) & ~(PAGE - 1) : len; /* off and out are aligned then */
    int fd = openat(w->dir, w->names + f->name, O_RDONLY | O_CLOEXEC | (w->direct ? O_DIRECT : 0));
    if (fd < 0)
        return -errno;
    int32_t rc = 0;
    uint32_t got = 0;
    while (got < len) {
        ssize_t n = pread(fd, out + got, ask - got, (off_t)(off + got));
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0) {
            rc = n < 0 ? -errno : -ENODATA; /* shorter than when it was opened */
            break;
        }
        got += (uint32_t)n;
        if (got < len && w->direct && got % PAGE) { /* only the end of a file comes unaligned */
            rc = -ENODATA;
            break;
        }
    }
    if (!rc && got > len)
        rc = -ESTALE; /* longer than when it was opened */
    if (!rc && (fstat(fd, &s) || !unchanged(f, &s)))
        rc = -ESTALE;
    close(fd);
    return rc;
}

static int32_t fill(const Flow *w, const Unit *u, uint8_t *out, uint32_t *got) {
    if (!w->folder) {
        *got = u->len;
        return take(w, &w->files[u->first], u->off, out, u->len);
    }
    uint32_t at = 0;
    for (uint32_t i = u->first; i < u->first + u->files; i++) {
        const File *f = &w->files[i];
        uint32_t len = u->files > 1 ? (uint32_t)f->size : u->len;
        /* around memory, a file is read at the next page and moved back against the one before */
        uint32_t to = w->direct ? (at + PAGE - 1) & ~(PAGE - 1) : at;
        int32_t rc = take(w, f, u->off, out + to, len);
        if (rc)
            return rc;
        if (to != at)
            memmove(out + at, out + to, len);
        at += len;
        /* In a folder the next file starts a new line. */
        if (u->off + len == f->size && len && out[at - 1] != '\n')
            out[at++] = '\n';
    }
    *got = at;
    return 0;
}

/* Whether every one of these whole lines is within the limit: a line in every `limit` bytes. */
static bool lines_within(const Flow *w, const uint8_t *bytes, uint32_t n) {
    for (uint32_t at = 0; n - at > w->limit;) {
        const uint8_t *end = memrchr(bytes + at, '\n', w->limit);
        if (!end)
            return false;
        at = (uint32_t)(end - bytes) + 1;
    }
    return true;
}

/* Runs the rule on the lines that lie wholly inside bytes `from`..`got` of a piece, after
 * the end of the first line, which may have begun before. */
static void run_part(Flow *w, Rule *rule, uint32_t slot, const uint8_t *bytes, uint32_t from, uint32_t got) {
    const uint8_t *first = memchr(bytes + from, '\n', got - from);
    uint32_t head = from, tail = from;
    memset(w->part[slot].sums, 0, sizeof w->part[slot].sums);
    w->part[slot].long_line = false;
    if (first) {
        head = (uint32_t)(first - bytes) + 1;
        tail = (uint32_t)((const uint8_t *)memrchr(bytes + from, '\n', got - from) - bytes) + 1;
        w->part[slot].long_line = !lines_within(w, bytes + head, tail - head);
        if (tail > head && !w->part[slot].long_line)
            rule(bytes + head, tail - head, w->part[slot].sums);
    }
    w->part[slot].head = head;
    w->part[slot].tail = tail;
    w->part[slot].ran = true;
}

/* Units read before the program takes them: two for each reader, AHEAD at least. */
static uint32_t ahead(const Flow *w) { return w->target > AHEAD / 2 ? 2 * w->target : AHEAD; }

static uint8_t *at(const Flow *w, uint32_t slot) { return w->ring + (size_t)w->buf[slot] * w->stride; }

static void release(Flow *w) { /* with the lock held: the program is done with this unit */
    w->spare[w->spares++] = w->buf[w->done % SLOTS];
    w->pos = 0;
    w->done++;
}

/* Where a file of a split group lies in the slot: on a page, with room for a newline. */
static uint32_t padded(uint64_t size) { return (uint32_t)((size + PAGE) & ~(uint64_t)(PAGE - 1)); }

/* A split group's files, each at its page, moved together with a newline where one is
 * missing: what fill would have given. */
static uint32_t pack(const Flow *w, const Unit *u, uint8_t *out) {
    uint32_t at = 0, from = 0;
    for (uint32_t i = u->first; i < u->first + u->files; i++) {
        uint32_t len = (uint32_t)w->files[i].size;
        memmove(out + at, out + from, len);
        at += len;
        if (len && out[at - 1] != '\n')
            out[at++] = '\n';
        from += padded(len);
    }
    return at;
}

/* The unit's last reader is done with it. With the lock held. */
static void filled(Flow *w, uint32_t k, uint32_t got) {
    w->got[k % SLOTS] = got;
    w->full[k % SLOTS] = k + 1;
    pthread_cond_signal(&w->ready);
}

/* One file of a split group, unit `k`: with a rule it is read into the reader's own
 * buffer and added up there, whole lines as it is; without, into its page of the slot. */
static void one_file(Flow *w, uint32_t k, uint32_t i, uint32_t from, uint8_t *own) {
    uint32_t slot = k % SLOTS, n = (uint32_t)w->files[i].size;
    Rule *rule = w->part[slot].rule;
    uint8_t *into = rule ? own : at(w, slot) + from;
    uint64_t sums[SUMS] = {0};
    bool within = true;
    int32_t rc = take(w, &w->files[i], 0, into, n);
    if (!rc && rule && n) {
        if (into[n - 1] != '\n')
            into[n++] = '\n';
        within = lines_within(w, into, n);
        if (within)
            rule(into, n, sums);
    }
    pthread_mutex_lock(&w->lock);
    if (rule && !rc) {
        for (uint32_t j = 0; j < SUMS; j++)
            w->part[slot].sums[j] += sums[j];
        w->part[slot].own += n;
        w->part[slot].long_line |= !within;
    }
    if (rc) {
        if (!w->error)
            w->error = rc;
        pthread_cond_signal(&w->ready);
    } else if (!--w->left[slot]) {
        uint32_t got = 0;
        if (!rule) {
            pthread_mutex_unlock(&w->lock);
            got = pack(w, &w->units[k], at(w, slot));
            pthread_mutex_lock(&w->lock);
        }
        w->part[slot].ran = rule != NULL;
        filled(w, k, got);
    }
}

static void *reader(void *arg) {
    Flow *w = arg;
    pthread_mutex_lock(&w->lock);
    uint8_t *own = w->own + (size_t)w->owners++ * (SUM_SLOT + PAGE);
    for (;;) {
        while (!w->stop && !w->error &&
               (w->active >= w->target ||
                (w->file == w->file_end && (w->next >= w->nunits || w->next >= w->done + ahead(w)))))
            pthread_cond_wait(&w->room, &w->lock);
        if (w->stop || w->error)
            break;
        uint32_t k, slot, got = 0;
        bool single = w->file < w->file_end; /* one file of a group already opened */
        if (single) {
            k = w->next - 1;
            slot = k % SLOTS;
        } else {
            k = w->next++;
            slot = k % SLOTS;
            const Unit *u = &w->units[k];
            w->buf[slot] = w->spare[--w->spares]; /* one is free: fewer than SLOTS are out */
            w->part[slot].rule = w->rule;
            w->part[slot].ran = false;
            w->part[slot].own = 0;
            if (w->split && u->files > 1) {
                single = true;
                w->file = u->first;
                w->file_end = u->first + u->files;
                w->file_at = 0;
                w->left[slot] = u->files;
                memset(w->part[slot].sums, 0, sizeof w->part[slot].sums);
                w->part[slot].long_line = false;
                w->part[slot].head = w->part[slot].tail = 0;
            }
        }
        uint32_t file = w->file, from = w->file_at;
        if (single) {
            w->file++;
            w->file_at += padded(w->files[file].size);
        }
        Rule *rule = w->part[slot].rule;
        w->active++;
        pthread_mutex_unlock(&w->lock);
        if (single) {
            one_file(w, k, file, from, own); /* returns with the lock held */
            w->active--;
        } else {
            uint8_t *bytes = at(w, slot);
            /* with a rule, the piece is read and computed where it stays in this core's
             * cache, and the slot gets only the two cut lines the program has to join */
            uint8_t *into = rule && w->slot == SUM_SLOT ? own : bytes;
            int32_t rc = fill(w, &w->units[k], into, &got);
            if (!rc && rule) {
                run_part(w, rule, slot, into, 0, got);
                if (into != bytes && !w->part[slot].long_line) {
                    uint32_t head = w->part[slot].head, tail = w->part[slot].tail;
                    memcpy(bytes, into, head);
                    memcpy(bytes + tail, into + tail, got - tail);
                }
            }
            pthread_mutex_lock(&w->lock);
            w->active--;
            if (rc && !w->error)
                w->error = rc;
            filled(w, k, got);
            pthread_cond_signal(&w->room);
        }
    }
    pthread_mutex_unlock(&w->lock);
    return NULL;
}

static void staff(Flow *w) { /* with the lock held */
    while (w->threads < w->target) {
        if (pthread_create(&w->thread[w->threads], NULL, reader, w)) {
            if (!w->threads && !w->error)
                w->error = -EAGAIN;
            w->target = w->threads ? w->threads : 1;
            break;
        }
        w->threads++;
    }
    pthread_cond_broadcast(&w->room);
}

/* Every few units in which the program had to wait, the rate they came at is looked at.
 * A folder's readers are doubled as long as that brings a tenth more, and the last
 * doubling is undone when it does not: the first window after a change is not counted.
 * Then, if the bytes come much slower than they have, twice in a row, half the readers
 * are used. A program that is the slow side leaves all this alone.
 * shortcut: neither is tried on a hard disk. */
static void measure(Flow *w) { /* with the lock held */
    bool probing = w->folder && w->probe != UINT32_MAX;
    /* a window is an amount of bytes, shorter while searching, to settle early */
    if (w->window_bytes < (probing ? (uint64_t)w->target * 3 * GROUP : (uint64_t)(2 * w->target + 8) * SLOT))
        return;
    double now = seconds(), span = now - w->window_start;
    double cpu = seconds_on(CLOCK_PROCESS_CPUTIME_ID), ran = cpu - w->cpu_start;
    w->cpu_start = cpu;
    if (probing && ran > 0.5 * span * cores()) {
        w->probe = UINT32_MAX; /* the cores are the limit, not the requests */
        if (w->target > READERS)
            w->target = READERS;
    } else if (w->waited > span / 5) {
        double rate = w->window_bytes / (span + 1e-9);
        if (probing) {
            if (w->probe++ % 2) { /* not the first after a change */
                bool paid = rate > w->before * 1.1;
                if (paid && w->target < MOST) {
                    w->before = rate;
                    w->target *= 2;
                    staff(w);
                } else {
                    if (!paid)
                        w->target /= 2;
                    w->probe = UINT32_MAX;
                    w->best = w->before > rate ? w->before : rate;
                }
            }
        } else {
            w->losses = rate < w->best * 0.6 ? w->losses + 1 : 0;
            if (rate > w->best)
                w->best = rate;
            if (w->losses >= 2 && w->target > 4) {
                w->target /= 2;
                w->losses = 0;
                w->best = rate;
            }
        }
    }
    w->window_bytes = 0;
    w->waited = 0;
    w->window_start = now;
}

static int by_name(const void *a, const void *b, void *names) {
    return strcmp((char *)names + ((const File *)a)->name, (char *)names + ((const File *)b)->name);
}

static int32_t add_file(Flow *w, const char *name, const struct stat *s) {
    size_t n = strlen(name) + 1;
    if (w->nfiles >= MAX_FILES || w->names_len + n > NAMES)
        return -E2BIG;
    memcpy(w->names + w->names_len, name, n);
    w->files[w->nfiles++] = (File){(uint64_t)s->st_ino, (uint64_t)s->st_size, (uint64_t)s->st_mtim.tv_sec,
                                   (uint64_t)s->st_mtim.tv_nsec, (uint64_t)s->st_ctim.tv_sec,
                                   (uint64_t)s->st_ctim.tv_nsec, w->names_len};
    w->names_len += (uint32_t)n;
    return 0;
}

/* The regular files of the folder whose name does not start with a dot, by name. */
static int32_t list(Flow *w) {
    union {
        char bytes[32768];
        uint64_t align;
    } buf;
    for (;;) {
        long n = syscall(SYS_getdents64, w->dir, buf.bytes, sizeof buf.bytes);
        if (n < 0)
            return -errno;
        if (!n)
            break;
        for (long at = 0; at < n;) {
            const char *entry = buf.bytes + at;
            uint16_t reclen;
            memcpy(&reclen, entry + 16, sizeof reclen);
            const char *name = entry + 19;
            at += reclen;
            if (name[0] == '.')
                continue;
            struct stat s;
            if (fstatat(w->dir, name, &s, 0))
                return -errno;
            if (!S_ISREG(s.st_mode))
                continue;
            int32_t rc = add_file(w, name, &s);
            if (rc)
                return rc;
        }
    }
    qsort_r(w->files, w->nfiles, sizeof *w->files, by_name, w->names);
    return 0;
}

/* Adds how many pages of this file were looked at, over a spread of it, and how many of
 * them are in memory. */
static void look(int dir, const char *name, uint64_t size, uint64_t *seen, uint64_t *there) {
    unsigned char in[4096];
    long page = sysconf(_SC_PAGESIZE);
    int fd = openat(dir, name, O_RDONLY | O_CLOEXEC);
    if (fd < 0)
        return;
    uint8_t *map = size ? mmap(NULL, size, PROT_READ, MAP_SHARED, fd, 0) : MAP_FAILED;
    uint64_t pages = (size + page - 1) / page;
    for (uint64_t at = 0; map != MAP_FAILED && at < pages; at += pages / 16 + sizeof in) {
        uint64_t n = pages - at < sizeof in ? pages - at : sizeof in;
        if (mincore(map + at * page, n * page, in))
            break;
        for (uint64_t i = 0; i < n; i++)
            *there += in[i] & 1;
        *seen += n;
    }
    if (map != MAP_FAILED)
        munmap(map, size);
    close(fd);
}

/* Whether to go around memory: a file, or the files of a folder, mostly not in it are
 * faster read straight from the disk; mostly in it, they are taken from there. A folder is
 * judged on 32 of its files. */
static bool absent(const Flow *w) {
    uint64_t seen = 0, there = 0, total = 0;
    for (uint32_t i = 0; i < w->nfiles; i++)
        total += w->files[i].size;
    if (total <= 8 * SLOT)
        return false;
    uint32_t step = w->nfiles / 32 + 1;
    for (uint32_t i = step / 2; i < w->nfiles; i += step)
        look(w->dir, w->names + w->files[i].name, w->files[i].size, &seen, &there);
    if (!seen || there >= seen / 2)
        return false;
    /* some file systems refuse it */
    int probe = openat(w->dir, w->names + w->files[0].name, O_RDONLY | O_CLOEXEC | O_DIRECT);
    if (probe < 0)
        return false;
    close(probe);
    return true;
}

static int by_inode(const void *a, const void *b, void *names) {
    const File *x = a, *y = b;
    if (x->ino != y->ino)
        return x->ino < y->ino ? -1 : 1;
    return by_name(a, b, names);
}

static void plan(Flow *w, uint32_t slot) {
    uint32_t group = GROUP < slot / 2 ? GROUP : slot / 2;
    w->slot = slot;
    w->stride = slot + PAGE;
    w->nunits = 0;
    for (uint32_t i = 0; i < w->nfiles;) {
        uint64_t size = w->files[i].size;
        if ((w->split ? padded(size) : size) > group) {
            for (uint64_t off = 0; off < size; off += slot)
                w->units[w->nunits++] = (Unit){i, 1, off, size - off < slot ? (uint32_t)(size - off) : slot};
            i++;
            continue;
        }
        uint32_t first = i;
        uint64_t total = 0, taken = 0; /* of the files, and of the slot */
        for (; i < w->nfiles && i - first < GROUP_FILES && total < group; i++) {
            uint64_t next = w->files[i].size, room = w->split ? padded(next) : next;
            if (room > group || taken + room > slot)
                break;
            total += next;
            taken += room;
        }
        w->units[w->nunits++] = (Unit){first, i - first, 0, (uint32_t)total};
    }
}

void zc_flow_close(Flow *w) {
    if (!w)
        return;
    pthread_mutex_lock(&w->lock);
    w->stop = 1;
    pthread_cond_broadcast(&w->room);
    pthread_mutex_unlock(&w->lock);
    for (uint32_t i = 0; i < w->threads; i++)
        pthread_join(w->thread[i], NULL);
    if (w->dir >= 0)
        close(w->dir);
    if (w->ring)
        munmap(w->ring, RING);
    if (w->files)
        munmap(w->files, w->map);
    if (w->units)
        munmap(w->units, w->table);
    pthread_mutex_destroy(&w->lock);
    pthread_cond_destroy(&w->room);
    pthread_cond_destroy(&w->ready);
    munmap(w, sizeof *w);
}

Flow *zc_flow_open(const char *path, bool any_order, int32_t *out_err) {
    struct stat s;
    int32_t rc = 0;
    Flow *w = reserve(sizeof *w);
    if (!w) {
        *out_err = -ENOMEM;
        return NULL;
    }
    pthread_mutex_init(&w->lock, NULL);
    pthread_cond_init(&w->room, NULL);
    pthread_cond_init(&w->ready, NULL);
    w->dir = AT_FDCWD;
    if (stat(path, &s)) {
        rc = -errno;
        goto fail;
    }
    w->folder = S_ISDIR(s.st_mode);
    if (!w->folder && !S_ISREG(s.st_mode)) {
        rc = -EINVAL; /* shortcut: no pipes or devices, their size is not known */
        goto fail;
    }
    w->map = (size_t)MAX_FILES * sizeof(File) + NAMES;
    w->files = reserve(w->map);
    w->ring = reserve(RING);
    if (!w->files || !w->ring) {
        rc = -ENOMEM;
        goto fail;
    }
    w->names = (char *)(w->files + MAX_FILES);
    w->carry = w->ring + (size_t)SLOTS * (SLOT + PAGE);
    w->own = w->carry + CARRY + SLOT;
    if (w->folder) {
        w->dir = open(path, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        rc = w->dir < 0 ? -errno : list(w);
        if (!rc && any_order)
            qsort_r(w->files, w->nfiles, sizeof *w->files, by_inode, w->names);
    } else {
        rc = add_file(w, path, &s);
    }
    if (rc)
        goto fail;
    uint64_t pieces = 0;
    for (uint32_t i = 0; i < w->nfiles; i++)
        pieces += w->files[i].size / SUM_SLOT + 1; /* the smallest pieces */
    if (pieces > UINT32_MAX / 2) {
        rc = -E2BIG;
        goto fail;
    }
    w->table = (pieces + 1) * sizeof(Unit);
    w->units = reserve(w->table);
    if (!w->units) {
        rc = -ENOMEM;
        goto fail;
    }
    for (uint32_t i = 0; i < SLOTS; i++)
        w->spare[i] = (uint16_t)(SLOTS - 1 - i);
    w->spares = SLOTS;
    w->direct = absent(w);
    w->split = SPLIT && w->folder && w->direct;
    plan(w, SLOT);
    w->target = w->folder ? READERS : w->direct ? PIECES : 4;
    w->window_start = seconds();
    w->cpu_start = seconds_on(CLOCK_PROCESS_CPUTIME_ID);
    *out_err = 0;
    return w;
fail:
    *out_err = rc;
    zc_flow_close(w);
    return NULL;
}

bool zc_flow_ok(const Flow *w) { return w != NULL; }
uint32_t zc_flow_requests(const Flow *w) { return w->target; }

/* The rest of the flow through `rule`: `sums` (8 of them) get the totals of what it adds.
 * Only for a rule whose total does not depend on where the text is cut between two lines,
 * nor on the order, and that may run on several threads. `room` bounds a line, as the
 * buffer does for zc_flow_read. 0, or -errno; the error is final. */
int64_t zc_flow_sum(Flow *w, Rule *rule, uint64_t *sums, uint64_t room) {
    if (!w->threads && !w->done) { /* nothing read yet */
        /* the program does not count on the order here, and files read from the disk in
         * inode order are read near where they lie */
        if (w->folder && w->direct)
            qsort_r(w->files, w->nfiles, sizeof *w->files, by_inode, w->names);
        plan(w, SUM_SLOT);
    }
    uint8_t *line = w->carry; /* a line cut by the slots' edges, put back together */
    uint32_t have = w->carried;
    pthread_mutex_lock(&w->lock);
    w->limit = room < CARRY ? (uint32_t)room : CARRY;
    if (!w->limit || have > w->limit)
        w->error = w->error ? w->error : -EMSGSIZE;
    w->rule = rule;
    /* the readers now do the work too: one file in memory wants one for each core */
    if (!w->folder) {
        long n = w->direct ? READERS : cores();
        w->target = n < 4 ? 4 : n > (long)READERS ? READERS : (uint32_t)n;
    }
    staff(w);
    while (!w->error && w->done < w->nunits) {
        uint32_t slot = w->done % SLOTS;
        if (w->full[slot] != w->done + 1) {
            double from = seconds();
            while (w->full[slot] != w->done + 1 && !w->error)
                pthread_cond_wait(&w->ready, &w->lock);
            w->waited += seconds() - from;
            continue;
        }
        pthread_mutex_unlock(&w->lock);
        const uint8_t *bytes = at(w, slot);
        uint32_t got = w->got[slot];
        if (!w->part[slot].ran || w->pos) /* read before the rule was there, or partly taken */
            run_part(w, rule, slot, bytes, w->pos, got);
        uint32_t head = w->part[slot].head, tail = w->part[slot].tail;
        bool long_line = w->part[slot].long_line;
        if (!long_line && head > w->pos) { /* what was carried ends here */
            uint32_t n = head - w->pos;
            long_line = (uint64_t)have + n > w->limit;
            if (!long_line) {
                memcpy(line + have, bytes + w->pos, n);
                rule(line, have + n, sums);
                have = 0;
            }
        }
        if (!long_line && got > tail) {
            long_line = (uint64_t)have + (got - tail) > w->limit;
            if (!long_line) {
                memcpy(line + have, bytes + tail, got - tail);
                have += got - tail;
            }
        }
        for (uint32_t i = 0; i < SUMS; i++)
            sums[i] += w->part[slot].sums[i];
        pthread_mutex_lock(&w->lock);
        if (long_line && !w->error)
            w->error = -EMSGSIZE;
        release(w);
        w->window_bytes += got + w->part[slot].own;
        measure(w);
        pthread_cond_broadcast(&w->room);
    }
    int32_t error = w->error;
    pthread_mutex_unlock(&w->lock);
    w->carried = 0;
    if (!error && have)
        rule(line, have, sums);
    return error;
}

/* The next whole lines, as many as `out` holds: their length, 0 at the end, or -errno.
 * The error is final. */
int64_t zc_flow_read(Flow *w, uint8_t *out, uint64_t room) {
    uint64_t n = w->carried;
    if (room < 2 * n || !room)
        return -EMSGSIZE;
    memcpy(out, w->carry, n);
    while (n < room) {
        pthread_mutex_lock(&w->lock);
        if (!w->threads)
            staff(w);
        if (w->done == w->nunits || w->error) {
            pthread_mutex_unlock(&w->lock);
            break;
        }
        uint32_t slot = w->done % SLOTS;
        if (w->full[slot] != w->done + 1) {
            /* Rather than wait with a good part in hand, let the program compute it. */
            if (n >= room / 4 && memchr(out, '\n', n)) {
                pthread_mutex_unlock(&w->lock);
                break;
            }
            double from = seconds();
            while (w->full[slot] != w->done + 1 && !w->error)
                pthread_cond_wait(&w->ready, &w->lock);
            w->waited += seconds() - from;
        }
        bool bad = w->error != 0;
        uint32_t got = bad ? 0 : w->got[slot];
        pthread_mutex_unlock(&w->lock);
        if (bad)
            break;
        uint64_t part = got - w->pos;
        if (part > room - n)
            part = room - n;
        memcpy(out + n, at(w, slot) + w->pos, part);
        n += part;
        w->pos += (uint32_t)part;
        if (w->pos == got) {
            pthread_mutex_lock(&w->lock);
            release(w);
            w->window_bytes += got;
            measure(w);
            pthread_cond_broadcast(&w->room);
            pthread_mutex_unlock(&w->lock);
        }
    }
    pthread_mutex_lock(&w->lock);
    int32_t error = w->error;
    bool end = w->done == w->nunits;
    pthread_mutex_unlock(&w->lock);
    if (error)
        return error;
    w->carried = 0;
    if (end)
        return (int64_t)n;
    uint64_t cut = n;
    while (cut && out[cut - 1] != '\n')
        cut--;
    if (!cut || n - cut > CARRY) {
        pthread_mutex_lock(&w->lock);
        w->error = -EMSGSIZE; /* a line longer than `out` or than CARRY */
        pthread_mutex_unlock(&w->lock);
        return -EMSGSIZE;
    }
    w->carried = (uint32_t)(n - cut);
    memcpy(w->carry, out + cut, w->carried);
    return (int64_t)cut;
}
