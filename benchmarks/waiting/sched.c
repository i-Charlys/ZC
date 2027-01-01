/* The same workload as sched_table.zc, written the two usual ways:
 *   -DCORO : one ucontext coroutine per task, blocking-style code
 *   default: one switch state machine per task
 * Both keep deadlines in a binary heap. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef CORO
#include <ucontext.h>
#define STACK 16384
#endif

#define ROUNDS 10

typedef struct { int64_t due; int32_t id; } Ev;
static Ev *heap;
static int heap_len;

static void push(Ev e) {
    int i = heap_len++;
    while (i > 0 && heap[(i - 1) / 2].due > e.due) { heap[i] = heap[(i - 1) / 2]; i = (i - 1) / 2; }
    heap[i] = e;
}

static Ev pop(void) {
    Ev top = heap[0], last = heap[--heap_len];
    int i = 0;
    for (;;) {
        int c = 2 * i + 1;
        if (c >= heap_len) break;
        if (c + 1 < heap_len && heap[c + 1].due < heap[c].due) c++;
        if (heap[c].due >= last.due) break;
        heap[i] = heap[c];
        i = c;
    }
    heap[i] = last;
    return top;
}

static int64_t nap(int64_t id, int64_t left) { return (id * 7919 + left * 104729) % 1000 + 1; }
static int64_t now, sum, wakes;

#ifdef CORO
static ucontext_t sched_ctx;
static ucontext_t *ctx;

static void vsleep(int id, int64_t ms) {
    push((Ev){now + ms, id});
    swapcontext(&ctx[id], &sched_ctx);
}

static void task(int id) {
    for (int left = ROUNDS; left > 0; left--) {
        vsleep(id, nap(id, left));
        sum += (int64_t)(id + 1) * now;
        wakes++;
    }
}
#else
typedef struct { int pc; int left; } Task;
static Task *tasks;

static void step(int id) {
    Task *t = &tasks[id];
    switch (t->pc) {
    case 0:
        t->left = ROUNDS;
        for (; t->left > 0; t->left--) {
            push((Ev){now + nap(id, t->left), id});
            t->pc = 1;
            return;
    case 1:
            sum += (int64_t)(id + 1) * now;
            wakes++;
        }
    }
}
#endif

int main(void) {
    const char *env = getenv("ZW_N");
    int n = env ? atoi(env) : 1000;
    heap = malloc((size_t)n * sizeof *heap);
#ifdef CORO
    ctx = malloc((size_t)n * sizeof *ctx);
    char *stacks = malloc((size_t)n * STACK);
    for (int i = 0; i < n; i++) {
        getcontext(&ctx[i]);
        ctx[i].uc_stack.ss_sp = stacks + (size_t)i * STACK;
        ctx[i].uc_stack.ss_size = STACK;
        ctx[i].uc_link = &sched_ctx;
        makecontext(&ctx[i], (void (*)(void))task, 1, i);
        swapcontext(&sched_ctx, &ctx[i]);
    }
    while (heap_len) {
        Ev e = pop();
        now = e.due;
        swapcontext(&sched_ctx, &ctx[e.id]);
    }
#else
    tasks = calloc((size_t)n, sizeof *tasks);
    for (int i = 0; i < n; i++) step(i);
    while (heap_len) {
        Ev e = pop();
        now = e.due;
        step(e.id);
    }
#endif
    printf("sum=%lld wakes=%lld\n", (long long)sum, (long long)wakes);
    return 0;
}
