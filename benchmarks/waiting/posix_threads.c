/* Reference: one thread per child, each one blocking in the usual POSIX calls. */
#define _GNU_SOURCE
#include <pthread.h>
#include "posix_kids.h"

static int64_t fds[ZW_KIDS];

static void *watch(void *arg) {
    int64_t i = (int64_t)(intptr_t)arg;
    zw_read_event(i, fds[i]);
    zw_wait_event(i);
    zw_msleep(10);
    zw_done_event(i);
    return NULL;
}

int main(void) {
    pthread_t t[ZW_KIDS];
    for (int i = 0; i < ZW_KIDS; i++) fds[i] = zw_spawn(i);
    for (int i = 0; i < ZW_KIDS; i++) pthread_create(&t[i], NULL, watch, (void *)(intptr_t)i);
    for (int i = 0; i < ZW_KIDS; i++) pthread_join(t[i], NULL);
    return 0;
}
