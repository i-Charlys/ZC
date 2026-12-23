/* Host & initramfs C11 POSIX IPC + supervision harness for ZC-generated zc_plasma_supervisor_gen.c.
 *
 * Build & run with:
 *   ../../bin/zc --strict-syntax --emit-lib --emit-c /tmp/zc_plasma_supervisor_gen.c zc_plasma_supervisor.zc
 *   gcc -std=c11 -O3 -UNDEBUG -Wall -Wextra -Werror -I../../csrc zc_plasma_supervisor_test.c -o /tmp/zc_plasma_test && /tmp/zc_plasma_test
 *   clang -std=c11 -O2 -g -UNDEBUG -Wall -Wextra -Werror -Wpedantic -fsanitize=undefined -fno-sanitize-recover=all -I../../csrc zc_plasma_supervisor_test.c -o /tmp/zc_plasma_ubsan && /tmp/zc_plasma_ubsan
 */

#define _GNU_SOURCE

#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#if defined(__linux__) && defined(SYS_memfd_create)
#include <sys/mman.h>
#ifndef MFD_CLOEXEC
#define MFD_CLOEXEC 0x0001U
#endif
#endif

#ifndef ZC_PLASMA_GEN_HEADER
#define ZC_PLASMA_GEN_HEADER "/tmp/zc_plasma_supervisor_gen.c"
#endif

#include ZC_PLASMA_GEN_HEADER

enum {
    TEST_PLASMA_MAX_TILES = 16u,
    TEST_SHM_OK = 0u,
    TEST_SHM_ERR_DIM = 1u,
    TEST_SHM_ERR_STRIDE = 2u,
    TEST_SHM_ERR_OVERFLOW = 3u,
    TEST_SHM_ERR_BOUNDS = 4u,
};
#define TEST_PLASMA_MAX_SHM_BYTES 268435456ULL

typedef struct {
    uint32_t width;
    uint32_t height;
    uint32_t stride;
    uint32_t bpp;
    uint64_t offset;
    uint64_t declared_pool_size;
    uint32_t tile_x;
    uint32_t tile_y;
    uint32_t tile_w;
    uint32_t tile_h;
} ZcIpcAttachMsg;

typedef struct {
    uint32_t verdict;
    uint32_t tile_slot;
    uint64_t actual_fd_size;
} ZcIpcReplyMsg;

static int create_shm_fd(size_t size_bytes) {
    int fd = -1;
#if defined(__linux__) && defined(SYS_memfd_create)
    fd = (int)syscall(SYS_memfd_create, "zc_plasma_shm", MFD_CLOEXEC);
    if (fd >= 0) {
        if (ftruncate(fd, (off_t)size_bytes) != 0) {
            close(fd);
            return -1;
        }
        return fd;
    }
#endif
    /* Fallback for freestanding / older kernels without memfd_create */
    FILE *fp = tmpfile();
    if (!fp) {
        return -1;
    }
    int tmp_fd = dup(fileno(fp));
    fclose(fp);
    if (tmp_fd < 0) {
        return -1;
    }
    if (ftruncate(tmp_fd, (off_t)size_bytes) != 0) {
        close(tmp_fd);
        return -1;
    }
    return tmp_fd;
}

static int send_msg_with_fd(int sock, const ZcIpcAttachMsg *msg, int fd_to_send) {
    struct iovec iov;
    memset(&iov, 0, sizeof(iov));
    iov.iov_base = (void *)(uintptr_t)msg;
    iov.iov_len = sizeof(*msg);

    struct msghdr hdr;
    memset(&hdr, 0, sizeof(hdr));
    hdr.msg_iov = &iov;
    hdr.msg_iovlen = 1;

    _Alignas(struct cmsghdr) unsigned char cmsg_buf[CMSG_SPACE(sizeof(int))];
    memset(cmsg_buf, 0, sizeof(cmsg_buf));
    if (fd_to_send >= 0) {
        hdr.msg_control = cmsg_buf;
        hdr.msg_controllen = sizeof(cmsg_buf);
        struct cmsghdr *cm = CMSG_FIRSTHDR(&hdr);
        cm->cmsg_level = SOL_SOCKET;
        cm->cmsg_type = SCM_RIGHTS;
        cm->cmsg_len = CMSG_LEN(sizeof(int));
        memcpy(CMSG_DATA(cm), &fd_to_send, sizeof(int));
    }

    ssize_t n = sendmsg(sock, &hdr, 0);
    return (n == (ssize_t)sizeof(*msg)) ? 0 : -1;
}

static int recv_msg_with_fd(int sock, ZcIpcAttachMsg *msg, int *out_fd) {
    *out_fd = -1;
    struct iovec iov;
    memset(&iov, 0, sizeof(iov));
    iov.iov_base = msg;
    iov.iov_len = sizeof(*msg);

    _Alignas(struct cmsghdr) unsigned char cmsg_buf[CMSG_SPACE(sizeof(int))];
    memset(cmsg_buf, 0, sizeof(cmsg_buf));

    struct msghdr hdr;
    memset(&hdr, 0, sizeof(hdr));
    hdr.msg_iov = &iov;
    hdr.msg_iovlen = 1;
    hdr.msg_control = cmsg_buf;
    hdr.msg_controllen = sizeof(cmsg_buf);

    ssize_t n = recvmsg(sock, &hdr, 0);
    if (n != (ssize_t)sizeof(*msg)) {
        return -1;
    }

    struct cmsghdr *cm = CMSG_FIRSTHDR(&hdr);
    if (cm && cm->cmsg_level == SOL_SOCKET && cm->cmsg_type == SCM_RIGHTS &&
        cm->cmsg_len >= CMSG_LEN(sizeof(int))) {
        int passed_fd = -1;
        memcpy(&passed_fd, CMSG_DATA(cm), sizeof(int));
        *out_fd = passed_fd;
    }
    return 0;
}

static int send_reply(int sock, const ZcIpcReplyMsg *rep) {
    ssize_t n = send(sock, rep, sizeof(*rep), 0);
    return (n == (ssize_t)sizeof(*rep)) ? 0 : -1;
}

static int recv_reply(int sock, ZcIpcReplyMsg *rep) {
    ssize_t n = recv(sock, rep, sizeof(*rep), MSG_WAITALL);
    return (n == (ssize_t)sizeof(*rep)) ? 0 : -1;
}

static void run_unit_checks(void) {
    /* Verify ZC emitted zero-padding alignment-sorted structs */
    _Static_assert(sizeof(ZcStruct_ZcShmBufferSpec) == 32u, "ZcShmBufferSpec must be 32B packed");
    _Static_assert(sizeof(ZcStruct_ZcTileSlot) == 32u, "ZcTileSlot must be 32B packed");

    /* 1. wl_shm bounds / stride / overflow validation */
    ZcStruct_ZcShmBufferSpec ok_buf = {
        .offset = 0u,
        .pool_size = (uint64_t)1920u * 1080u * 4u,
        .width = 1920u,
        .height = 1080u,
        .stride = 1920u * 4u,
        .bytes_per_pixel = 4u,
    };
    assert(zc_fn_zc_validate_wl_shm(ok_buf) == TEST_SHM_OK);
    assert(zc_fn_zc_plasma_validate_shm_buffer(ok_buf, ok_buf.pool_size) == TEST_SHM_OK);
    /* Untrusted client claims larger pool_size than actual fstat() fd size -> rejected */
    assert(zc_fn_zc_plasma_validate_shm_buffer(ok_buf, ok_buf.pool_size - 1u) == TEST_SHM_ERR_BOUNDS);

    ZcStruct_ZcShmBufferSpec bad_dim = ok_buf;
    bad_dim.width = 0u;
    assert(zc_fn_zc_validate_wl_shm(bad_dim) == TEST_SHM_ERR_DIM);

    ZcStruct_ZcShmBufferSpec huge_dim = ok_buf;
    huge_dim.height = 20000u;
    assert(zc_fn_zc_validate_wl_shm(huge_dim) == TEST_SHM_ERR_DIM);

    ZcStruct_ZcShmBufferSpec bad_stride = ok_buf;
    bad_stride.stride = 1920u * 4u - 1u;
    assert(zc_fn_zc_validate_wl_shm(bad_stride) == TEST_SHM_ERR_STRIDE);

    ZcStruct_ZcShmBufferSpec bad_overflow = {
        .offset = 0u,
        .pool_size = TEST_PLASMA_MAX_SHM_BYTES,
        .width = 1024u,
        .height = 16384u,
        .stride = 0xFFFFFFFFu,
        .bytes_per_pixel = 4u,
    };
    assert(zc_fn_zc_validate_wl_shm(bad_overflow) == TEST_SHM_ERR_OVERFLOW);

    ZcStruct_ZcShmBufferSpec bad_bounds = ok_buf;
    bad_bounds.offset = 64u;
    assert(zc_fn_zc_validate_wl_shm(bad_bounds) == TEST_SHM_ERR_BOUNDS);

    /* 2. Bounded generational tile scheduler (no OOM + anti-ABA + disjoint commit) */
    ZcStruct_ZcTileScheduler sched = zc_fn_zc_tile_sched_init();
    assert(sched.cap == TEST_PLASMA_MAX_TILES);
    assert(sched.active == 0u);

    uint32_t ids[TEST_PLASMA_MAX_TILES];
    uint32_t gens[TEST_PLASMA_MAX_TILES];
    for (uint32_t i = 0u; i < TEST_PLASMA_MAX_TILES; ++i) {
        uint32_t col = i % 4u;
        uint32_t row = i / 4u;
        ids[i] = zc_fn_zc_plasma_layout_tile(&sched, col * 128u, row * 128u, 128u, 128u);
        assert(ids[i] == i);
        gens[i] = sched.slots.data[i].gen;
    }
    assert(sched.active == TEST_PLASMA_MAX_TILES);

    /* Full pool rejects 17th tile cleanly (no OOM) */
    assert(zc_fn_zc_plasma_layout_tile(&sched, 900u, 900u, 64u, 64u) == TEST_PLASMA_MAX_TILES);
    assert(sched.dropped_frames == 1u);

    /* Pairwise disjoint 4x4 grid commits cleanly */
    assert(zc_fn_zc_tile_commit_frame(&sched) == 1u);
    assert(sched.frame_seq == 1u);

    /* Release with stale gen fails (anti-ABA) */
    assert(zc_fn_zc_tile_release(&sched, ids[0], gens[0] + 99u) == 0u);

    /* Release slot 0 with exact gen succeeds and bumps gen */
    assert(zc_fn_zc_tile_release(&sched, ids[0], gens[0]) == 1u);
    assert(sched.slots.data[0].gen == gens[0] + 1u);
    assert(sched.active == TEST_PLASMA_MAX_TILES - 1u);

    /* Double release rejected */
    assert(zc_fn_zc_tile_release(&sched, ids[0], gens[0]) == 0u);

    /* Acquire overlapping tile -> commit rejects cleanly */
    assert(zc_fn_zc_plasma_layout_tile(&sched, 128u, 0u, 64u, 64u) == 0u);
    assert(zc_fn_zc_tile_commit_frame(&sched) == 0u);
    assert(sched.dropped_frames == 2u);
}

static void supervisor_serve_one(int sock, ZcStruct_ZcTileScheduler *sched) {
    ZcIpcAttachMsg req;
    int shm_fd = -1;
    assert(recv_msg_with_fd(sock, &req, &shm_fd) == 0);

    ZcIpcReplyMsg rep;
    memset(&rep, 0, sizeof(rep));
    rep.tile_slot = TEST_PLASMA_MAX_TILES;

    if (shm_fd < 0) {
        rep.verdict = TEST_SHM_ERR_BOUNDS;
        assert(send_reply(sock, &rep) == 0);
        return;
    }

    struct stat st;
    if (fstat(shm_fd, &st) != 0 || st.st_size <= 0) {
        close(shm_fd);
        rep.verdict = TEST_SHM_ERR_BOUNDS;
        assert(send_reply(sock, &rep) == 0);
        return;
    }
    uint64_t actual_size = (uint64_t)st.st_size;
    rep.actual_fd_size = actual_size;
    close(shm_fd);

    ZcStruct_ZcShmBufferSpec spec = {
        .offset = req.offset,
        .pool_size = req.declared_pool_size,
        .width = req.width,
        .height = req.height,
        .stride = req.stride,
        .bytes_per_pixel = req.bpp,
    };

    rep.verdict = zc_fn_zc_plasma_validate_shm_buffer(spec, actual_size);
    if (rep.verdict == TEST_SHM_OK) {
        rep.tile_slot = zc_fn_zc_plasma_layout_tile(sched, req.tile_x, req.tile_y, req.tile_w, req.tile_h);
    }
    assert(send_reply(sock, &rep) == 0);
}

static void run_posix_ipc_supervision_test(void) {
    int fds[2] = { -1, -1 };
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, fds) == 0);

    pid_t pid = fork();
    assert(pid >= 0);

    if (pid == 0) {
        /* Child client: sends valid SHM fd, then spoofed oversized pool_size, then missing fd */
        close(fds[0]);
        int sock = fds[1];

        /* Case 1: valid 64x64 RGBA buffer (16384 bytes) over memfd/SCM_RIGHTS */
        const size_t valid_bytes = 64u * 64u * 4u;
        int fd_ok = create_shm_fd(valid_bytes);
        assert(fd_ok >= 0);
        ZcIpcAttachMsg m1 = {
            .width = 64u,
            .height = 64u,
            .stride = 64u * 4u,
            .bpp = 4u,
            .offset = 0u,
            .declared_pool_size = valid_bytes,
            .tile_x = 0u,
            .tile_y = 0u,
            .tile_w = 64u,
            .tile_h = 64u,
        };
        assert(send_msg_with_fd(sock, &m1, fd_ok) == 0);
        close(fd_ok);
        ZcIpcReplyMsg r1;
        assert(recv_reply(sock, &r1) == 0);
        assert(r1.verdict == TEST_SHM_OK);
        assert(r1.actual_fd_size == valid_bytes);
        assert(r1.tile_slot == 0u);

        /* Case 2: malformed client lies about pool_size (claims 65536B, sends 4096B memfd) */
        const size_t tiny_bytes = 4096u;
        int fd_small = create_shm_fd(tiny_bytes);
        assert(fd_small >= 0);
        ZcIpcAttachMsg m2 = {
            .width = 64u,
            .height = 64u,
            .stride = 64u * 4u,
            .bpp = 4u,
            .offset = 0u,
            .declared_pool_size = 65536u,
            .tile_x = 64u,
            .tile_y = 0u,
            .tile_w = 64u,
            .tile_h = 64u,
        };
        assert(send_msg_with_fd(sock, &m2, fd_small) == 0);
        close(fd_small);
        ZcIpcReplyMsg r2;
        assert(recv_reply(sock, &r2) == 0);
        assert(r2.verdict == TEST_SHM_ERR_BOUNDS);
        assert(r2.actual_fd_size == tiny_bytes);
        assert(r2.tile_slot == TEST_PLASMA_MAX_TILES);

        /* Case 3: malformed client sends zero SCM_RIGHTS fd */
        ZcIpcAttachMsg m3 = m1;
        assert(send_msg_with_fd(sock, &m3, -1) == 0);
        ZcIpcReplyMsg r3;
        assert(recv_reply(sock, &r3) == 0);
        assert(r3.verdict == TEST_SHM_ERR_BOUNDS);
        assert(r3.tile_slot == TEST_PLASMA_MAX_TILES);

        close(sock);
        _exit(0);
    }

    /* Parent supervisor: receives SCM_RIGHTS FDs, checks real fstat(), invokes ZC validator/scheduler */
    close(fds[1]);
    int sock = fds[0];
    ZcStruct_ZcTileScheduler sched = zc_fn_zc_tile_sched_init();

    supervisor_serve_one(sock, &sched);
    supervisor_serve_one(sock, &sched);
    supervisor_serve_one(sock, &sched);

    assert(sched.active == 1u);
    assert(zc_fn_zc_tile_commit_frame(&sched) == 1u);
    assert(sched.frame_seq == 1u);
    close(sock);

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
}

int main(void) {
    run_unit_checks();
    run_posix_ipc_supervision_test();
    printf("zc_plasma_supervisor_test: ALL PASSED (unit=OK ipc_scm_rights=OK fork_waitpid=OK)\n");
    return 0;
}
