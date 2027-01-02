/* disk.c FILE: FILE of lines, kept as it is and as independent 1 MiB frames (lz4,
 * zstd -1 and -3), each read from the disk by threads that unfold a frame into a
 * buffer they reuse and count in it: the unfolded form is never written to memory
 * as a whole. The frames are made beside FILE for the test, and removed.
 *   cc -O3 -march=native -pthread disk.c -o disk -lzstd -llz4 */
#define main bench_main
#include "../readshape/bench.c"
#undef main
#include <lz4.h>
#include <zstd.h>

#define RAW (1 << 20)

enum { PLAIN, LZ4, ZSTD1, ZSTD3 };

typedef struct { uint64_t off; uint32_t len, raw; } Frame;
static Frame *frames;

typedef struct { int how, fd, unpack_only; long count; atomic_long next; Piece *pieces; } Work;

static void unpack(int how, const uint8_t *in, uint32_t len, uint8_t *out, uint32_t raw) {
    if (how == LZ4) {
        if (LZ4_decompress_safe((const char *)in, (char *)out, len, raw) != (int)raw) die("lz4");
    } else if (ZSTD_decompress(out, raw, in, len) != raw) die("zstd");
}

static void *frame_reader(void *arg) {
    Work *w = arg;
    uint8_t *in, *out;
    if (posix_memalign((void **)&in, 4096, RAW * 2) || posix_memalign((void **)&out, 4096, RAW)) die("memory");
    for (;;) {
        long k = atomic_fetch_add(&w->next, 1);
        if (k >= w->count) break;
        Frame *f = &frames[k];
        uint64_t from = f->off & ~4095ull, to = (f->off + f->len + 4095) & ~4095ull;
        read_at(w->fd, in, to - from, from, f->off + f->len - from);
        const uint8_t *text = in + (f->off - from);
        if (w->how != PLAIN) { unpack(w->how, text, f->len, out, f->raw); text = out; }
        take(&(Job){.kernel = c_kernel}, &w->pieces[k], text, f->raw);
    }
    free(in);
    free(out);
    return 0;
}

static double scan(const char *name, int how, long count, int threads, uint64_t *out) {
    Work w = {.how = how, .count = count, .pieces = malloc(count * sizeof(Piece))};
    w.fd = open_uncached(name, 1);
    drop(name);
    pthread_t t[64];
    double start = now();
    for (int i = 0; i < threads; i++) if (pthread_create(&t[i], 0, frame_reader, &w)) die("thread");
    for (int i = 0; i < threads; i++) pthread_join(t[i], 0);
    join(&(Job){.kernel = c_kernel, .pieces = w.pieces, .count = count}, out);
    double ms = now() - start;
    close(w.fd);
    free(w.pieces);
    return ms;
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "use: disk FILE\n"); return 2; }
    int fd = open(argv[1], O_RDONLY);
    struct stat s;
    if (fd < 0 || fstat(fd, &s)) die(argv[1]);
    const uint8_t *data = mmap(0, s.st_size, PROT_READ, MAP_SHARED, fd, 0);
    if (data == MAP_FAILED) die("mmap");
    long count = (s.st_size + RAW - 1) / RAW;
    frames = malloc(count * sizeof *frames);
    uint8_t *packed = malloc(ZSTD_compressBound(RAW));
    const char *label[] = {"as it is", "lz4", "zstd -1", "zstd -3"};
    uint64_t truth[2] = {0, 0};
    for (int how = PLAIN; how <= ZSTD3; how++) {
        char name[4200];
        snprintf(name, sizeof name, "%s.frames", argv[1]);
        FILE *o = fopen(name, "wb");
        if (!o) die(name);
        uint64_t at = 0;
        double packing = now(), one_core = 0;
        for (long k = 0; k < count; k++) {
            uint32_t raw = s.st_size - k * RAW < RAW ? s.st_size - k * RAW : RAW;
            const uint8_t *src = data + k * RAW;
            size_t len = raw;
            if (how == LZ4) len = LZ4_compress_default((const char *)src, (char *)packed, raw, ZSTD_compressBound(RAW));
            else if (how != PLAIN) len = ZSTD_compress(packed, ZSTD_compressBound(RAW), src, raw, how == ZSTD1 ? 1 : 3);
            if (fwrite(how == PLAIN ? src : packed, 1, len, o) != len) die("write");
            frames[k] = (Frame){at, len, raw};
            at += len;
        }
        if (fflush(o) || fsync(fileno(o))) die("write");
        fclose(o);
        packing = now() - packing;
        if (how != PLAIN) { /* one core, from memory: unfolding alone */
            static uint8_t out[RAW];
            int f = open(name, O_RDONLY);
            const uint8_t *all = mmap(0, at, PROT_READ, MAP_PRIVATE | MAP_POPULATE, f, 0);
            if (all == MAP_FAILED) die("mmap");
            double start = now();
            for (long k = 0; k < count; k++) unpack(how, all + frames[k].off, frames[k].len, out, frames[k].raw);
            one_core = s.st_size / (now() - start) / 1e6;
            munmap((void *)all, at);
            close(f);
        }
        double ms[5];
        uint64_t got[2];
        for (int r = 0; r < 5; r++) {
            ms[r] = scan(name, how, count, 16, got);
            if (how == PLAIN && !r) memcpy(truth, got, sizeof truth);
            if (memcmp(got, truth, sizeof truth)) die("wrong answer");
        }
        qsort(ms, 5, sizeof *ms, by_value);
        printf("%-9s ratio %4.1f  from the disk %5.0f ms (%.0f-%.0f)", label[how], (double)s.st_size / at, ms[2], ms[0], ms[4]);
        if (how != PLAIN) printf("  unfolds %.1f GB/s a core  made in %.1f s", one_core, packing / 1000);
        puts("");
        fflush(stdout);
        unlink(name);
    }
    return 0;
}
