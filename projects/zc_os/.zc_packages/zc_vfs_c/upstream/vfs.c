/* zc_vfs_c: In-memory POSIX-style VFS inode table & ring-buffer IPC pipe. */
#include <stdint.h>

#define ZC_VFS_MAX_INODES 64
#define ZC_PIPE_CAP 64

static int zc_ino_used[ZC_VFS_MAX_INODES];
static int zc_ino_parent[ZC_VFS_MAX_INODES];
static int zc_ino_type[ZC_VFS_MAX_INODES];
static int zc_ino_size[ZC_VFS_MAX_INODES];
static uint64_t zc_ino_hash[ZC_VFS_MAX_INODES];
static int zc_vfs_count = 0;
static int zc_vfs_bytes = 0;

static uint32_t zc_pipe_buf[ZC_PIPE_CAP];
static int zc_pipe_head = 0;
static int zc_pipe_tail = 0;
static int zc_pipe_count = 0;

void vfs_init(void) {
    int i;
    zc_vfs_count = 0;
    zc_vfs_bytes = 0;
    for (i = 0; i < ZC_VFS_MAX_INODES; ++i) {
        zc_ino_used[i] = 0;
        zc_ino_parent[i] = 0;
        zc_ino_type[i] = 0;
        zc_ino_size[i] = 0;
        zc_ino_hash[i] = 0ULL;
    }
    /* Root inode 0 */
    zc_ino_used[0] = 1;
    zc_ino_type[0] = 2;
    zc_vfs_count = 1;
}

int vfs_create(int parent_id, int type, int size_bytes, uint64_t hash) {
    int i;
    if (parent_id < 0 || parent_id >= ZC_VFS_MAX_INODES || size_bytes < 0) {
        return -1;
    }
    for (i = 1; i < ZC_VFS_MAX_INODES; ++i) {
        if (zc_ino_used[i] == 0) {
            zc_ino_used[i] = 1;
            zc_ino_parent[i] = parent_id;
            zc_ino_type[i] = type;
            zc_ino_size[i] = size_bytes;
            zc_ino_hash[i] = hash;
            zc_vfs_count = zc_vfs_count + 1;
            zc_vfs_bytes = zc_vfs_bytes + size_bytes;
            return i;
        }
    }
    return -1;
}

int vfs_unlink(int inode) {
    if (inode <= 0 || inode >= ZC_VFS_MAX_INODES || zc_ino_used[inode] == 0) {
        return -1;
    }
    zc_vfs_bytes = zc_vfs_bytes - zc_ino_size[inode];
    zc_ino_used[inode] = 0;
    zc_ino_size[inode] = 0;
    zc_ino_hash[inode] = 0ULL;
    zc_vfs_count = zc_vfs_count - 1;
    return 0;
}

int vfs_inode_count(void) {
    return zc_vfs_count;
}

int vfs_total_bytes(void) {
    return zc_vfs_bytes;
}

void pipe_init(void) {
    int i;
    zc_pipe_head = 0;
    zc_pipe_tail = 0;
    zc_pipe_count = 0;
    for (i = 0; i < ZC_PIPE_CAP; ++i) {
        zc_pipe_buf[i] = 0U;
    }
}

int pipe_write_u32(uint32_t v) {
    if (zc_pipe_count >= ZC_PIPE_CAP) {
        return -1;
    }
    zc_pipe_buf[zc_pipe_tail] = v;
    zc_pipe_tail = (zc_pipe_tail + 1) % ZC_PIPE_CAP;
    zc_pipe_count = zc_pipe_count + 1;
    return 0;
}

uint32_t pipe_read_u32(void) {
    uint32_t v;
    if (zc_pipe_count <= 0) {
        return 0U;
    }
    v = zc_pipe_buf[zc_pipe_head];
    zc_pipe_head = (zc_pipe_head + 1) % ZC_PIPE_CAP;
    zc_pipe_count = zc_pipe_count - 1;
    return v;
}

int pipe_len(void) {
    return zc_pipe_count;
}

int vfs_selftest(void) {
    int ino;
    uint32_t v;
    vfs_init();
    pipe_init();
    ino = vfs_create(0, 1, 4096, 12345ULL);
    if (ino <= 0 || vfs_inode_count() != 2 || vfs_total_bytes() != 4096) {
        return 0;
    }
    if (pipe_write_u32(0xCAFEBABEU) != 0 || pipe_len() != 1) {
        return 0;
    }
    v = pipe_read_u32();
    if (v != 0xCAFEBABEU || pipe_len() != 0) {
        return 0;
    }
    if (vfs_unlink(ino) != 0 || vfs_inode_count() != 1) {
        return 0;
    }
    return 1;
}
