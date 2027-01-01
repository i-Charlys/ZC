/* zc_sandbox.h — `#[sandbox]`: the kernel enforces what `#[caps]` on main denies.
 *
 * The compiler checks capabilities in ZC code; it cannot check `raw {}` or C.
 * This installs a seccomp filter before main runs its body, so that code gets
 * EPERM too. It is a deny list, not an allow list:
 *   no `net` : creating, connecting, accepting and sending on sockets
 *   no `fs`  : opening, creating, removing and renaming files
 *   no `ffi` : execve
 *   always   : ptrace, other processes' memory, io_uring, mounts, namespaces
 * Descriptors already open stay usable, and `time`, `env`, `stdin`, `stdout`
 * have no kernel rule. Linux x86-64 and AArch64; anything else fails to build.
 * Zero heap.
 */
#ifndef ZC_SANDBOX_H
#define ZC_SANDBOX_H

#if !defined(__linux__) || !(defined(__x86_64__) || defined(__aarch64__))
#error "#[sandbox] is implemented for Linux x86-64 and AArch64 only"
#endif

#include <errno.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/prctl.h>
#include <sys/syscall.h>

#define ZC_SANDBOX_NET 1u
#define ZC_SANDBOX_FS  2u
#define ZC_SANDBOX_FFI 4u

static void zc_sandbox_enter(unsigned allowed) {
    static const int always[] = {
        SYS_ptrace, SYS_process_vm_readv, SYS_process_vm_writev, SYS_io_uring_setup,
        SYS_io_uring_enter, SYS_io_uring_register, /* a ring may be inherited already set up */
        SYS_open_by_handle_at, SYS_mount, SYS_umount2, SYS_pivot_root, SYS_chroot,
        SYS_setns, SYS_unshare, SYS_bpf, SYS_perf_event_open, SYS_keyctl,
    };
    static const int net[] = {
        SYS_socket, SYS_connect, SYS_bind, SYS_listen, SYS_accept4, SYS_sendto,
        SYS_sendmsg, SYS_sendmmsg,
#ifdef SYS_accept
        SYS_accept,
#endif
    };
    static const int fs[] = {
        SYS_openat, SYS_unlinkat, SYS_mkdirat, SYS_mknodat, SYS_linkat, SYS_symlinkat,
        SYS_fchmodat, SYS_fchownat, SYS_truncate, SYS_utimensat,
#ifdef SYS_openat2
        SYS_openat2,
#endif
#ifdef SYS_open
        SYS_open, SYS_creat, SYS_unlink, SYS_rmdir, SYS_mkdir, SYS_mknod, SYS_link,
        SYS_symlink, SYS_chmod, SYS_chown, SYS_lchown,
#endif
#ifdef SYS_rename
        SYS_rename,
#endif
#ifdef SYS_renameat
        SYS_renameat,
#endif
#ifdef SYS_renameat2
        SYS_renameat2,
#endif
    };
    static const int exec[] = { SYS_execve, SYS_execveat };

    struct sock_filter code[200];
    size_t n = 0;
#define ZC_SB(c, k, jt, jf) (code[n++] = (struct sock_filter){ (c), (jt), (jf), (k) })
#define ZC_SB_DENY(list)                                                          \
    for (size_t i = 0; i < sizeof(list) / sizeof((list)[0]); i++) {               \
        ZC_SB(BPF_JMP | BPF_JEQ | BPF_K, (unsigned)(list)[i], 0, 1);              \
        ZC_SB(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM, 0, 0);                  \
    }
    ZC_SB(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch), 0, 0);
#ifdef __x86_64__
    ZC_SB(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0);
#else
    ZC_SB(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_AARCH64, 1, 0);
#endif
    ZC_SB(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS, 0, 0);
    ZC_SB(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr), 0, 0);
#ifdef __x86_64__
    /* The x32 ABI reaches the same calls under other numbers. */
    ZC_SB(BPF_JMP | BPF_JGE | BPF_K, 0x40000000u, 0, 1);
    ZC_SB(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM, 0, 0);
#endif
    ZC_SB_DENY(always)
    if (!(allowed & ZC_SANDBOX_NET)) ZC_SB_DENY(net)
    if (!(allowed & ZC_SANDBOX_FS)) ZC_SB_DENY(fs)
    if (!(allowed & ZC_SANDBOX_FFI)) ZC_SB_DENY(exec)
    ZC_SB(BPF_RET | BPF_K, SECCOMP_RET_ALLOW, 0, 0);
#undef ZC_SB_DENY
#undef ZC_SB

    struct sock_fprog prog = { (unsigned short)n, code };
    /* Fail closed: a program that asked for a sandbox does not run without one. */
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 ||
        prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog) != 0) {
        perror("zc: cannot enter the sandbox");
        exit(126);
    }
}

#endif /* ZC_SANDBOX_H */
