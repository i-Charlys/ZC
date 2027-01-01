/* zc_reload_impl.h — used only by the code the compiler generates for
 * zc_reload.h: hand the tables to the next program through an anonymous file.
 * Zero heap. */
#ifndef ZC_RELOAD_IMPL_H
#define ZC_RELOAD_IMPL_H

#if defined(_WIN32)
#error "zc_reload.h needs POSIX (fexecve)"
#endif

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#include "zc_table_state.h"

extern char **environ;
#if !defined(__APPLE__)
extern int fexecve(int fd, char *const argv[], char *const envp[]);
#endif

#define ZC_RELOAD_ENV "ZC_RELOAD_FD"

typedef struct {
    ZcStateTable *tbl;
    uint8_t *scratch; /* at least tbl->arena_bytes */
    size_t scratch_bytes;
} zc_reload_slot;

static inline int zc_reload_io(int fd, void *data, size_t n, bool writing) {
    uint8_t *p = (uint8_t *)data;
    while (n != 0) {
        ssize_t done = writing ? write(fd, p, n) : read(fd, p, n);
        if (done < 0 && errno == EINTR) continue;
        if (done <= 0) return -1;
        p += done;
        n -= (size_t)done;
    }
    return 0;
}

/* The new program is read, never run, to learn whether it expects these tables. */
static inline int zc_reload_expects(int fd, const char *marker, size_t len) {
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < (off_t)len) return 0;
    size_t size = (size_t)st.st_size;
    char *file = (char *)mmap(NULL, size, PROT_READ, MAP_PRIVATE, fd, 0);
    if (file == MAP_FAILED) return 0;
    int found = 0;
    for (const char *at = file, *end = file + size - len + 1; !found && at < end; at++) {
        at = (const char *)memchr(at, marker[0], (size_t)(end - at));
        if (at == NULL) break;
        found = memcmp(at, marker, len) == 0;
    }
    munmap(file, size);
    return found;
}

static inline int zc_reload_state_file(void) {
#if defined(__linux__) && defined(SYS_memfd_create)
    return (int)syscall(SYS_memfd_create, "zc-state", 0u); /* in memory, inherited by exec */
#else
    FILE *f = tmpfile();
    return f == NULL ? -1 : dup(fileno(f));
#endif
}

static inline int32_t zc_reload_exec(
    const char *path, const char *marker, size_t marker_len, const zc_reload_slot *slots, uint32_t n
) {
    int exe = open(path, O_RDONLY | O_CLOEXEC);
    if (exe < 0) return 1;
    if (!zc_reload_expects(exe, marker, marker_len)) {
        close(exe);
        return 2;
    }
    int state = zc_reload_state_file();
    char number[16];
    bool ok = state >= 0;
    for (uint32_t i = 0; ok && i < n; i++) {
        ZcTableSnapshot snap;
        ok = zc_table_snapshot(slots[i].tbl, &snap, slots[i].scratch, slots[i].scratch_bytes) == ZC_TABLE_OK
             && zc_reload_io(state, &snap, sizeof snap, true) == 0
             && zc_reload_io(state, snap.data, snap.data_bytes, true) == 0;
    }
    if (ok && lseek(state, 0, SEEK_SET) == 0) {
        snprintf(number, sizeof number, "%d", state);
        if (setenv(ZC_RELOAD_ENV, number, 1) == 0) {
            fflush(NULL);
            char *argv[] = { (char *)path, NULL };
#if defined(__APPLE__)
            /* No fexecve: run by path. A file swapped since the check is still refused by
             * zc_reload_load if its tables differ, which stops the new program. */
            execve(path, argv, environ);
#else
            fexecve(exe, argv, environ); /* the very file that was checked */
#endif
            unsetenv(ZC_RELOAD_ENV);
        }
    }
    if (state >= 0) close(state);
    close(exe);
    return 3;
}

/* 0: not started by zc_reload. 1: tables filled. A failure here stops the
 * program: it must not go on with half of the old state. */
static inline int zc_reload_load(const zc_reload_slot *slots, uint32_t n) {
    const char *number = getenv(ZC_RELOAD_ENV);
    if (number == NULL) return 0;
    int state = atoi(number);
    unsetenv(ZC_RELOAD_ENV);
    for (uint32_t i = 0; i < n; i++) {
        ZcTableSnapshot snap;
        if (zc_reload_io(state, &snap, sizeof snap, false) != 0 || snap.data_bytes > slots[i].scratch_bytes
            || zc_reload_io(state, slots[i].scratch, snap.data_bytes, false) != 0) {
            fputs("zc: the state handed over cannot be read\n", stderr);
            abort();
        }
        snap.data = slots[i].scratch;
        if (zc_table_restore(slots[i].tbl, &snap) != ZC_TABLE_OK) {
            fputs("zc: the state handed over does not fit the tables\n", stderr);
            abort();
        }
    }
    close(state);
    return 1;
}

#endif /* ZC_RELOAD_IMPL_H */
