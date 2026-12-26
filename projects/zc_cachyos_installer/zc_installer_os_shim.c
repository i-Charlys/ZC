/*
 * zc_installer_os_shim.c — Minimal Zero-Heap POSIX OS Boundary for zc_cachyos_installer.zc
 *
 * Strictly ISO C11 + POSIX.1-2008:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free)
 *   - Fixed stack buffers only (PATH_MAX-bounded, 16 KiB copy chunk)
 *   - Compiles cleanly under GCC, Clang, and `zig cc -target x86_64-linux-musl`
 *     with `-std=c11 -O3 -Wall -Wextra -Werror`.
 */

#ifndef _POSIX_C_SOURCE
#  define _POSIX_C_SOURCE 200809L
#endif

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#define ZC_INST_MAX_PATH 1024

static int zc_inst_copy_cstr(const uint8_t *src, int64_t len, char out[ZC_INST_MAX_PATH]) {
    if (src == NULL || len <= 0 || len >= ZC_INST_MAX_PATH) {
        return -1;
    }
    memcpy(out, src, (size_t)len);
    out[len] = '\0';
    return 0;
}

int32_t zc_inst_path_exists(const uint8_t *path, int64_t len) {
    char p[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(path, len, p) != 0) {
        return 0;
    }
    return (access(p, F_OK) == 0) ? 1 : 0;
}

int32_t zc_inst_is_dir_nonempty(const uint8_t *path, int64_t len) {
    char p[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(path, len, p) != 0) {
        return 0;
    }
    DIR *d = opendir(p);
    if (d == NULL) {
        return 0;
    }
    int32_t nonempty = 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (strcmp(ent->d_name, ".") != 0 && strcmp(ent->d_name, "..") != 0) {
            nonempty = 1;
            break;
        }
    }
    (void)closedir(d);
    return nonempty;
}

int32_t zc_inst_mkdir_p(const uint8_t *path, int64_t len, uint32_t mode) {
    char p[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(path, len, p) != 0) {
        return -1;
    }
    char cur[ZC_INST_MAX_PATH];
    size_t n = strlen(p);
    if (n == 0u) {
        return -1;
    }
    memcpy(cur, p, n + 1u);
    if (n > 1u && cur[n - 1u] == '/') {
        cur[n - 1u] = '\0';
    }
    for (char *s = cur + 1; *s != '\0'; ++s) {
        if (*s == '/') {
            *s = '\0';
            if (mkdir(cur, (mode_t)mode) != 0 && errno != EEXIST) {
                return -errno;
            }
            *s = '/';
        }
    }
    if (mkdir(cur, (mode_t)mode) != 0 && errno != EEXIST) {
        return -errno;
    }
    return 0;
}

int64_t zc_inst_read_file(const uint8_t *path, int64_t plen, uint8_t *dst, int64_t cap) {
    char p[ZC_INST_MAX_PATH];
    if (dst == NULL || cap < 0 || zc_inst_copy_cstr(path, plen, p) != 0) {
        return -1;
    }
    int fd = open(p, O_RDONLY);
    if (fd < 0) {
        return -errno;
    }
    int64_t total = 0;
    while (total < cap) {
        ssize_t n = read(fd, dst + total, (size_t)(cap - total));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            int err = errno;
            (void)close(fd);
            return -err;
        }
        if (n == 0) {
            break;
        }
        total += (int64_t)n;
    }
    (void)close(fd);
    return total;
}

static int32_t zc_inst_write_all(int fd, const uint8_t *data, int64_t dlen) {
    int64_t off = 0;
    while (off < dlen) {
        ssize_t n = write(fd, data + off, (size_t)(dlen - off));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return -errno;
        }
        off += (int64_t)n;
    }
    return 0;
}

int32_t zc_inst_write_file(
    const uint8_t *path,
    int64_t plen,
    const uint8_t *data,
    int64_t dlen,
    uint32_t mode) {
    char p[ZC_INST_MAX_PATH];
    if (data == NULL && dlen > 0) {
        return -EINVAL;
    }
    if (dlen < 0 || zc_inst_copy_cstr(path, plen, p) != 0) {
        return -EINVAL;
    }
    int fd = open(p, O_WRONLY | O_CREAT | O_TRUNC, (mode_t)mode);
    if (fd < 0) {
        return -errno;
    }
    int32_t rc = 0;
    if (dlen > 0) {
        rc = zc_inst_write_all(fd, data, dlen);
    }
    if (rc == 0) {
        if (fchmod(fd, (mode_t)mode) != 0) {
            rc = -errno;
        }
    }
    if (close(fd) != 0 && rc == 0) {
        rc = -errno;
    }
    return rc;
}

int32_t zc_inst_copy_file(
    const uint8_t *src,
    int64_t slen,
    const uint8_t *dst,
    int64_t dlen,
    uint32_t mode) {
    char sp[ZC_INST_MAX_PATH];
    char dp[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(src, slen, sp) != 0 || zc_inst_copy_cstr(dst, dlen, dp) != 0) {
        return -EINVAL;
    }
    int in_fd = open(sp, O_RDONLY);
    if (in_fd < 0) {
        return -errno;
    }
    int out_fd = open(dp, O_WRONLY | O_CREAT | O_TRUNC, (mode_t)mode);
    if (out_fd < 0) {
        int err = errno;
        (void)close(in_fd);
        return -err;
    }
    uint8_t chunk[16384];
    int32_t rc = 0;
    for (;;) {
        ssize_t n = read(in_fd, chunk, sizeof(chunk));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            rc = -errno;
            break;
        }
        if (n == 0) {
            break;
        }
        rc = zc_inst_write_all(out_fd, chunk, (int64_t)n);
        if (rc != 0) {
            break;
        }
    }
    if (rc == 0 && fchmod(out_fd, (mode_t)mode) != 0) {
        rc = -errno;
    }
    (void)close(in_fd);
    if (close(out_fd) != 0 && rc == 0) {
        rc = -errno;
    }
    return rc;
}

/* Streaming bounded-buffer case-insensitive substring scan (for CA bundle check). */
int32_t zc_inst_file_contains(
    const uint8_t *path,
    int64_t plen,
    const uint8_t *needle,
    int64_t nlen) {
    char p[ZC_INST_MAX_PATH];
    if (needle == NULL || nlen <= 0 || nlen > 256 || zc_inst_copy_cstr(path, plen, p) != 0) {
        return -1;
    }
    int fd = open(p, O_RDONLY);
    if (fd < 0) {
        return -1;
    }
    uint8_t buf[16384 + 256];
    int64_t carry = 0;
    int32_t found = 0;
    for (;;) {
        ssize_t n = read(fd, buf + carry, 16384u);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            (void)close(fd);
            return -1;
        }
        if (n == 0) {
            break;
        }
        int64_t total = carry + (int64_t)n;
        for (int64_t i = 0; i + nlen <= total; ++i) {
            int match = 1;
            for (int64_t j = 0; j < nlen; ++j) {
                uint8_t a = buf[i + j];
                uint8_t b = needle[j];
                if (a >= 'A' && a <= 'Z') {
                    a = (uint8_t)(a + 32u);
                }
                if (b >= 'A' && b <= 'Z') {
                    b = (uint8_t)(b + 32u);
                }
                if (a != b) {
                    match = 0;
                    break;
                }
            }
            if (match) {
                found = 1;
                break;
            }
        }
        if (found) {
            break;
        }
        int64_t keep = nlen - 1;
        if (keep > total) {
            keep = total;
        }
        memmove(buf, buf + total - keep, (size_t)keep);
        carry = keep;
    }
    (void)close(fd);
    return found;
}

int32_t zc_inst_run_cmd(const uint8_t *cmd, int64_t clen) {
    char cbuf[ZC_INST_MAX_PATH * 2];
    if (cmd == NULL || clen <= 0 || clen >= (int64_t)sizeof(cbuf)) {
        return -1;
    }
    memcpy(cbuf, cmd, (size_t)clen);
    cbuf[clen] = '\0';
    pid_t pid = fork();
    if (pid < 0) {
        return -errno;
    }
    if (pid == 0) {
        execl("/bin/sh", "sh", "-c", cbuf, (char *)NULL);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return -errno;
        }
    }
    if (WIFEXITED(status)) {
        return WEXITSTATUS(status);
    }
    return 128;
}

int32_t zc_inst_chown_user(const uint8_t *path, int64_t plen, uint32_t uid, uint32_t gid) {
    char p[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(path, plen, p) != 0) {
        return -EINVAL;
    }
    if (chown(p, (uid_t)uid, (gid_t)gid) != 0) {
        return -errno;
    }
    return 0;
}

int32_t zc_inst_symlink_force(
    const uint8_t *target,
    int64_t tlen,
    const uint8_t *linkpath,
    int64_t llen) {
    char tp[ZC_INST_MAX_PATH];
    char lp[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(target, tlen, tp) != 0 || zc_inst_copy_cstr(linkpath, llen, lp) != 0) {
        return -EINVAL;
    }
    (void)unlink(lp);
    if (symlink(tp, lp) != 0) {
        return -errno;
    }
    return 0;
}

int32_t zc_inst_remove_file(const uint8_t *path, int64_t plen) {
    char p[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(path, plen, p) != 0) {
        return -EINVAL;
    }
    if (unlink(p) != 0 && errno != ENOENT) {
        return -errno;
    }
    return 0;
}

int32_t zc_inst_copy_csrc_headers(
    const uint8_t *src_dir,
    int64_t slen,
    const uint8_t *dst_dir,
    int64_t dlen) {
    char sdir[ZC_INST_MAX_PATH];
    char ddir[ZC_INST_MAX_PATH];
    if (zc_inst_copy_cstr(src_dir, slen, sdir) != 0 || zc_inst_copy_cstr(dst_dir, dlen, ddir) != 0) {
        return -EINVAL;
    }
    DIR *d = opendir(sdir);
    if (d == NULL) {
        return -errno;
    }
    int32_t copied = 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        size_t nl = strlen(ent->d_name);
        if (nl < 3u || ent->d_name[nl - 2u] != '.' || ent->d_name[nl - 1u] != 'h') {
            continue;
        }
        char sp[ZC_INST_MAX_PATH];
        char dp[ZC_INST_MAX_PATH];
        int sn = snprintf(sp, sizeof(sp), "%s/%s", sdir, ent->d_name);
        int dn = snprintf(dp, sizeof(dp), "%s/%s", ddir, ent->d_name);
        if (sn <= 0 || sn >= ZC_INST_MAX_PATH || dn <= 0 || dn >= ZC_INST_MAX_PATH) {
            continue;
        }
        if (zc_inst_copy_file((const uint8_t *)sp, (int64_t)sn, (const uint8_t *)dp, (int64_t)dn, 0644u) == 0) {
            copied++;
        }
    }
    (void)closedir(d);
    return copied;
}

int32_t zc_inst_is_host_x86_64(void) {
#if defined(__x86_64__) || defined(_M_X64)
    return 1;
#else
    return 0;
#endif
}
