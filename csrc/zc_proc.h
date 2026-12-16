#ifndef ZC_PROC_H
#define ZC_PROC_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>

static inline int64_t zc_proc_self_exe(uint8_t *buf, size_t cap) {
    if (!buf || cap == 0u) return -1;
    DWORD n = GetModuleFileNameA(NULL, (LPSTR)buf, (DWORD)cap);
    if (n == 0u || (size_t)n >= cap) return -1;
    buf[n] = 0u;
    return (int64_t)n;
}

static inline void zc_proc_fmt_cmdline(char *dst, size_t cap, const char *exe, const char *arg1, const char *arg2) {
    size_t pos = 0u;
    const char *parts[3] = { exe, arg1, arg2 };
    for (int p = 0; p < 3; p++) {
        const char *s = parts[p];
        if (!s || !s[0]) continue;
        if (pos > 0u && pos + 1u < cap) dst[pos++] = ' ';
        if (pos + 1u < cap) dst[pos++] = '"';
        for (size_t j = 0u; s[j] != '\0' && pos + 2u < cap; j++) {
            dst[pos++] = s[j];
        }
        if (pos + 1u < cap) dst[pos++] = '"';
    }
    if (pos < cap) dst[pos] = '\0';
    else if (cap > 0u) dst[cap - 1u] = '\0';
}

static inline int32_t zc_proc_spawn_wait(const char *exe, const char *arg1, const char *arg2) {
    if (!exe || !exe[0]) return -1;
    char cmd[2048];
    zc_proc_fmt_cmdline(cmd, sizeof(cmd), exe, arg1, arg2);
    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    memset(&si, 0, sizeof(si));
    si.cb = (DWORD)sizeof(si);
    memset(&pi, 0, sizeof(pi));
    if (!CreateProcessA(exe, cmd, NULL, NULL, FALSE, 0u, NULL, NULL, &si, &pi)) {
        return -1;
    }
    WaitForSingleObject(pi.hProcess, INFINITE);
    DWORD code = 1u;
    GetExitCodeProcess(pi.hProcess, &code);
    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);
    return (int32_t)code;
}

static inline int32_t zc_proc_spawn_batch(const char *exe, const char *arg1, int32_t count) {
    if (!exe || !exe[0] || count <= 0) return count == 0 ? 0 : -1;
    char cmd[2048];
    zc_proc_fmt_cmdline(cmd, sizeof(cmd), exe, arg1, NULL);
    HANDLE procs[64];
    int32_t launched = 0;
    int32_t first_err = 0;
    while (launched < count) {
        int32_t batch = count - launched;
        if (batch > 64) batch = 64;
        int32_t n_ok = 0;
        for (int32_t i = 0; i < batch; i++) {
            STARTUPINFOA si;
            PROCESS_INFORMATION pi;
            memset(&si, 0, sizeof(si));
            si.cb = (DWORD)sizeof(si);
            memset(&pi, 0, sizeof(pi));
            if (CreateProcessA(exe, cmd, NULL, NULL, FALSE, 0u, NULL, NULL, &si, &pi)) {
                CloseHandle(pi.hThread);
                procs[n_ok++] = pi.hProcess;
            } else if (first_err == 0) {
                first_err = -1;
            }
        }
        if (n_ok > 0) {
            WaitForMultipleObjects((DWORD)n_ok, procs, TRUE, INFINITE);
            for (int32_t i = 0; i < n_ok; i++) {
                DWORD code = 1u;
                GetExitCodeProcess(procs[i], &code);
                if (code != 0u && first_err == 0) first_err = (int32_t)code;
                CloseHandle(procs[i]);
            }
        }
        launched += batch;
    }
    return first_err;
}

#else /* POSIX: Linux & macOS */

#include <spawn.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#endif

extern char **environ;

static inline int64_t zc_proc_self_exe(uint8_t *buf, size_t cap) {
    if (!buf || cap <= 1u) return -1;
#if defined(__APPLE__)
    uint32_t sz = (uint32_t)cap;
    if (_NSGetExecutablePath((char *)buf, &sz) != 0) return -1;
    buf[cap - 1u] = 0u;
    return (int64_t)strlen((const char *)buf);
#else
    ssize_t n = readlink("/proc/self/exe", (char *)buf, cap - 1u);
    if (n < 0) return -1;
    buf[(size_t)n] = 0u;
    return (int64_t)n;
#endif
}

static inline int32_t zc_proc_spawn_wait(const char *exe, const char *arg1, const char *arg2) {
    if (!exe || !exe[0]) return -1;
    char *argv[4];
    int argc = 0;
    argv[argc++] = (char *)(uintptr_t)exe;
    if (arg1 && arg1[0]) argv[argc++] = (char *)(uintptr_t)arg1;
    if (arg2 && arg2[0]) argv[argc++] = (char *)(uintptr_t)arg2;
    argv[argc] = NULL;
    pid_t pid = -1;
    if (posix_spawn(&pid, exe, NULL, NULL, argv, environ) != 0) {
        return -1;
    }
    int st = 0;
    if (waitpid(pid, &st, 0) < 0) return -1;
    if (WIFEXITED(st)) return (int32_t)WEXITSTATUS(st);
    return -1;
}

static inline int32_t zc_proc_spawn_batch(const char *exe, const char *arg1, int32_t count) {
    if (!exe || !exe[0] || count <= 0) return count == 0 ? 0 : -1;
    char *argv[3];
    int argc = 0;
    argv[argc++] = (char *)(uintptr_t)exe;
    if (arg1 && arg1[0]) argv[argc++] = (char *)(uintptr_t)arg1;
    argv[argc] = NULL;
    pid_t pids[64];
    int32_t launched = 0;
    int32_t first_err = 0;
    while (launched < count) {
        int32_t batch = count - launched;
        if (batch > 64) batch = 64;
        int32_t n_ok = 0;
        for (int32_t i = 0; i < batch; i++) {
            pid_t pid = -1;
            if (posix_spawn(&pid, exe, NULL, NULL, argv, environ) == 0) {
                pids[n_ok++] = pid;
            } else if (first_err == 0) {
                first_err = -1;
            }
        }
        for (int32_t i = 0; i < n_ok; i++) {
            int st = 0;
            if (waitpid(pids[i], &st, 0) < 0) {
                if (first_err == 0) first_err = -1;
            } else if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
                if (first_err == 0) first_err = WIFEXITED(st) ? (int32_t)WEXITSTATUS(st) : -1;
            }
        }
        launched += batch;
    }
    return first_err;
}

#endif /* _WIN32 */

#endif /* ZC_PROC_H */
