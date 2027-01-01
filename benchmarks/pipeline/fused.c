/* The same four programs in one process, their sources untouched: compiled with
 * read/write/exit renamed to the functions below, each one on its own stack, with
 * memory pipes between them. One thread.
 *
 * NOT equivalent to separate processes, whatever the programs themselves see:
 * one PID, one address space (a crash takes all stages down), one CPU core. */
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>
#include <unistd.h>

#define PIPE_CAP 65536u /* Linux default */
#define STAGES 8
#define STACK (1u << 20)

typedef struct Pipe {
    unsigned char data[PIPE_CAP];
    size_t head, len;
    int writer_open, reader_open;
} Pipe;

typedef struct Task {
    ucontext_t ctx;
    Pipe *in, *out; /* NULL: the process's own stdin / stdout */
    int (*main)(int, char **);
    int argc;
    char **argv;
    int status, done;
} Task;

static Task tasks[STAGES];
static Pipe pipes[STAGES - 1];
static ucontext_t scheduler;
static Task *self;

static void block(void) { swapcontext(&self->ctx, &scheduler); }

static void finish(int status) {
    self->status = status;
    self->done = 1;
    if (self->in) self->in->reader_open = 0;
    if (self->out) self->out->writer_open = 0;
    swapcontext(&self->ctx, &scheduler);
}

void zw_exit(int code) { finish(code & 0xff); abort(); }

ssize_t zw_read(int fd, void *buf, size_t n) {
    if (fd != 0 || !self->in) return read(fd, buf, n);
    Pipe *p = self->in;
    if (n == 0) return 0;
    while (p->len == 0) {
        if (!p->writer_open) return 0; /* end of file */
        block();
    }
    if (n > p->len) n = p->len;
    size_t first = PIPE_CAP - p->head < n ? PIPE_CAP - p->head : n;
    memcpy(buf, p->data + p->head, first);
    memcpy((char *)buf + first, p->data, n - first);
    p->head = (p->head + n) % PIPE_CAP;
    p->len -= n;
    return (ssize_t)n;
}

ssize_t zw_write(int fd, const void *buf, size_t n) {
    if (fd != 1 || !self->out) return write(fd, buf, n);
    Pipe *p = self->out;
    size_t done = 0;
    while (done < n) {
        if (!p->reader_open) {
            struct sigaction sa;
            sigaction(SIGPIPE, NULL, &sa);
            if (sa.sa_handler == SIG_IGN) { errno = EPIPE; return done ? (ssize_t)done : -1; }
            finish(128 + SIGPIPE);
        }
        size_t room = PIPE_CAP - p->len;
        /* A write of at most PIPE_BUF bytes goes in whole. */
        if (room == 0 || (n <= PIPE_BUF && room < n)) { block(); continue; }
        size_t take = n - done < room ? n - done : room;
        size_t tail = (p->head + p->len) % PIPE_CAP;
        size_t first = PIPE_CAP - tail < take ? PIPE_CAP - tail : take;
        memcpy(p->data + tail, (const char *)buf + done, first);
        memcpy(p->data, (const char *)buf + done + first, take - first);
        p->len += take;
        done += take;
    }
    return (ssize_t)n;
}

int gen_main(int, char **);
int grep_main(int, char **);
int sort_main(int, char **);
int head_main(int, char **);

static void start(void) { finish(self->main(self->argc, self->argv) & 0xff); }

/* fused prog args... [: prog args...]...   Stage statuses go to stderr. */
int main(int argc, char **argv) {
    static char stacks[STAGES][STACK];
    int n = 0;
    for (int i = 1; i < argc && n < STAGES; n++) {
        Task *t = &tasks[n];
        t->main = !strcmp(argv[i], "gen") ? gen_main : !strcmp(argv[i], "grep") ? grep_main
                : !strcmp(argv[i], "sort") ? sort_main : !strcmp(argv[i], "head") ? head_main : NULL;
        if (!t->main) { fprintf(stderr, "unknown program %s\n", argv[i]); return 2; }
        t->argv = &argv[i];
        while (i < argc && strcmp(argv[i], ":")) i++, t->argc++;
        if (i < argc) argv[i++] = NULL;
    }
    for (int i = 0; i + 1 < n; i++) {
        pipes[i].writer_open = pipes[i].reader_open = 1;
        tasks[i].out = tasks[i + 1].in = &pipes[i];
    }
    for (int i = 0; i < n; i++) {
        getcontext(&tasks[i].ctx);
        tasks[i].ctx.uc_stack.ss_sp = stacks[i];
        tasks[i].ctx.uc_stack.ss_size = STACK;
        makecontext(&tasks[i].ctx, start, 0);
    }
    for (int live = n; live > 0;) {
        live = 0;
        for (int i = 0; i < n; i++) {
            if (tasks[i].done) continue;
            self = &tasks[i];
            swapcontext(&scheduler, &self->ctx);
            live += !self->done;
        }
    }
    for (int i = 0; i < n; i++) fprintf(stderr, "%d ", tasks[i].status);
    return tasks[n - 1].status;
}
