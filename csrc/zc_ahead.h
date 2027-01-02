/*
 * zc_ahead.h - the second thread of `ahead(p, decide, then)`.
 *
 * `then(p.guess)` runs here while the exact answer is found. It changes nothing
 * outside itself (checked by the compiler, E5303), so its result is either kept
 * or thrown away. A trap there only ends this thread: the program traps if, and
 * when, `then` runs with the exact answer.
 *
 * Include after zclang_rt.h with ZC_RT_CAN_RETREAT defined. If no thread can be
 * started, nothing runs ahead. No heap allocator of its own.
 */
#ifndef ZC_AHEAD_H
#define ZC_AHEAD_H

#include <stdbool.h>
#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <pthread.h>
#endif

/* As much stack as a main thread usually has. */
#define ZC_AHEAD_STACK ((size_t)8u << 20)

typedef struct ZcAhead {
    void (*run)(void *);
    void *arg;
    bool started, done;
#if defined(_WIN32)
    HANDLE thread;
#else
    pthread_t thread;
#endif
} ZcAhead;

static void zc_ahead_body(ZcAhead *a) {
    jmp_buf here;
    zc_rt_retreat_to = &here;
    if (setjmp(here) == 0) {
        a->run(a->arg);
        a->done = true;
    }
    zc_rt_retreat_to = NULL;
}

#if defined(_WIN32)
static DWORD WINAPI zc_ahead_thread(LPVOID a) {
    zc_ahead_body((ZcAhead *)a);
    return 0;
}
#else
static void *zc_ahead_thread(void *a) {
    zc_ahead_body((ZcAhead *)a);
    return NULL;
}
#endif

static inline void zc_ahead_start(ZcAhead *a, void (*run)(void *), void *arg) {
    a->run = run;
    a->arg = arg;
    a->done = false;
#if defined(_WIN32)
    a->thread = CreateThread(NULL, ZC_AHEAD_STACK, zc_ahead_thread, a,
                             STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    a->started = a->thread != NULL;
#else
    pthread_attr_t attr;
    a->started = false;
    if (pthread_attr_init(&attr) == 0) {
        (void)pthread_attr_setstacksize(&attr, ZC_AHEAD_STACK);
        a->started = pthread_create(&a->thread, &attr, zc_ahead_thread, a) == 0;
        (void)pthread_attr_destroy(&attr);
    }
#endif
}

/* Waits for the thread if it still runs. True when `run` went to its end. */
static inline bool zc_ahead_join(ZcAhead *a) {
    if (a->started) {
#if defined(_WIN32)
        (void)WaitForSingleObject(a->thread, INFINITE);
        (void)CloseHandle(a->thread);
#else
        (void)pthread_join(a->thread, NULL);
#endif
        a->started = false;
    }
    return a->done;
}

#endif /* ZC_AHEAD_H */
