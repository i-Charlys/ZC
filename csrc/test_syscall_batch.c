/*
 * test_syscall_batch.c - Verification & Real-OS Loopback UDP Benchmark for
 * `csrc/zcvid_syscall_batch.h` (Batched Vectorized UDP sendmmsg/recvmmsg &
 * Structured Zero-Heap-Allocation I/O Ring).
 *
 * Strictly ISO C11:
 *   - ZERO malloc/calloc/realloc/free
 *   - Strict-aliasing safe (memcpy for wire encoding/decoding)
 *   - Clean under:
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *       gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG \
 *           -fsanitize=undefined,address -fno-sanitize-recover=all
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "zcvid_syscall_batch.h"

#include <arpa/inet.h>
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <sys/select.h>
#include <sys/time.h>
#include <time.h>

/* =========================================================================
 * Helper Utilities (Zero Heap Allocation, Strict-Aliasing Safe)
 * ========================================================================= */

static bool wait_fd_readable(zc_io_sock_t fd, int timeout_ms) {
    int rc;
    do {
        fd_set rfds;
        FD_ZERO(&rfds);
        FD_SET(fd, &rfds);
        struct timeval tv;
        tv.tv_sec  = timeout_ms / 1000;
        tv.tv_usec = (timeout_ms % 1000) * 1000;
        rc = select((int)fd + 1, &rfds, NULL, NULL, &tv);
    } while (rc < 0 && errno == EINTR);
    return rc > 0;
}

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static uint32_t fnv1a_32(const uint8_t *data, size_t len) {
    uint32_t h = 2166136261u;
    for (size_t i = 0u; i < len; ++i) {
        h ^= (uint32_t)data[i];
        h *= 16777619u;
    }
    return h;
}

static void store_u32_le(uint8_t *dst, uint32_t v) {
    dst[0] = (uint8_t)(v & 0xFFu);
    dst[1] = (uint8_t)((v >> 8u) & 0xFFu);
    dst[2] = (uint8_t)((v >> 16u) & 0xFFu);
    dst[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

static uint32_t load_u32_le(const uint8_t *src) {
    return ((uint32_t)src[0]) |
           ((uint32_t)src[1] << 8u) |
           ((uint32_t)src[2] << 16u) |
           ((uint32_t)src[3] << 24u);
}

/* Packet wire layout (minimum 16 bytes):
 *   [0..3]   batch_id (LE u32)
 *   [4..7]   seq      (LE u32)
 *   [8..11]  pkt_len  (LE u32)
 *   [12..15] fnv1a_32 checksum over header[0..11] + body[16..pkt_len-1]
 *   [16..]   deterministic payload bytes
 */
static void build_test_packet(
    uint8_t *buf,
    uint32_t batch_id,
    uint32_t seq,
    uint32_t pkt_len
) {
    assert(pkt_len >= 16u && pkt_len <= ZC_IO_MAX_PKT_BYTES);
    store_u32_le(buf + 0u, batch_id);
    store_u32_le(buf + 4u, seq);
    store_u32_le(buf + 8u, pkt_len);
    store_u32_le(buf + 12u, 0u);
    for (uint32_t i = 16u; i < pkt_len; ++i) {
        buf[i] = (uint8_t)((batch_id * 37u + seq * 131u + i * 17u) & 0xFFu);
    }
    uint32_t h = fnv1a_32(buf, 12u);
    for (uint32_t i = 16u; i < pkt_len; ++i) {
        h ^= (uint32_t)buf[i];
        h *= 16777619u;
    }
    store_u32_le(buf + 12u, h);
}

static bool verify_test_packet(
    const uint8_t *buf,
    uint32_t       actual_len,
    uint32_t       expected_batch_id,
    uint32_t      *out_seq
) {
    if (actual_len < 16u || actual_len > ZC_IO_MAX_PKT_BYTES) {
        return false;
    }
    uint32_t batch_id = load_u32_le(buf + 0u);
    uint32_t seq      = load_u32_le(buf + 4u);
    uint32_t pkt_len  = load_u32_le(buf + 8u);
    uint32_t wire_sum = load_u32_le(buf + 12u);
    if (batch_id != expected_batch_id || pkt_len != actual_len) {
        return false;
    }
    uint32_t h = fnv1a_32(buf, 12u);
    for (uint32_t i = 16u; i < actual_len; ++i) {
        h ^= (uint32_t)buf[i];
        h *= 16777619u;
    }
    if (h != wire_sum) {
        return false;
    }
    if (out_seq != NULL) {
        *out_seq = seq;
    }
    return true;
}

static void assert_ring_invariant(const ZcIoBatchRing *ring) {
    assert(ring->in_flight == zc_io_ring_count_in_flight(ring));
}

static void create_loopback_udp_pair(
    zc_io_sock_t       *out_tx_fd,
    zc_io_sock_t       *out_rx_fd,
    struct sockaddr_in *out_rx_addr
) {
    int rx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    int tx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    assert(rx_fd >= 0);
    assert(tx_fd >= 0);

    int buf_bytes = 2 * 1024 * 1024;
    (void)setsockopt(rx_fd, SOL_SOCKET, SO_RCVBUF, &buf_bytes, (socklen_t)sizeof(buf_bytes));
    (void)setsockopt(tx_fd, SOL_SOCKET, SO_SNDBUF, &buf_bytes, (socklen_t)sizeof(buf_bytes));
    struct timeval rcv_to;
    rcv_to.tv_sec  = 2;
    rcv_to.tv_usec = 0;
    (void)setsockopt(rx_fd, SOL_SOCKET, SO_RCVTIMEO, &rcv_to, (socklen_t)sizeof(rcv_to));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port   = 0;
    int pton_rc = inet_pton(AF_INET, "127.0.0.1", &addr.sin_addr);
    assert(pton_rc == 1);

    int bind_rc = bind(rx_fd, (const struct sockaddr *)&addr, (socklen_t)sizeof(addr));
    assert(bind_rc == 0);

    socklen_t addr_len = (socklen_t)sizeof(addr);
    int name_rc = getsockname(rx_fd, (struct sockaddr *)&addr, &addr_len);
    assert(name_rc == 0);

    *out_tx_fd   = tx_fd;
    *out_rx_fd   = rx_fd;
    *out_rx_addr = addr;
}

/* =========================================================================
 * Suite 1: State-Machine, Boundary & Structured-Region Safety Guards
 * ========================================================================= */

static void suite_1_state_machine_and_guards(void) {
    static ZcIoBatchRing ring;
    uint8_t sample[64];
    uint8_t poison[64];
    uint8_t huge[ZC_IO_MAX_PKT_BYTES + 1u];

    memset(sample, 0x5A, sizeof(sample));
    memset(poison, 0xEE, sizeof(poison));
    memset(huge, 0x11, sizeof(huge));

    /* NULL argument guards */
    assert(zc_io_ring_init(NULL) == ZC_IO_ERR_INVALID_ARG);
    assert(zc_io_ring_stage_tx(NULL, 0u, sample, sizeof(sample)) == ZC_IO_ERR_INVALID_ARG);
    assert(zc_io_ring_close(NULL) == ZC_IO_ERR_INVALID_ARG);

    /* Fresh init */
    assert(zc_io_ring_init(&ring) == ZC_IO_OK);
    assert(ring.region_open == true);
    assert(ring.in_flight == 0u);
    assert_ring_invariant(&ring);
    for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
        assert(ring.slot_state[i] == ZC_IO_IDLE);
        assert(zc_io_slot_userspace_writable(ring.slot_state[i]) == true);
    }

    /* Boundary rejections: OOB slot, oversized payload (> 1500 B), NULL non-empty data */
    assert(zc_io_ring_stage_tx(&ring, ZC_IO_MAX_BATCH, sample, sizeof(sample)) == ZC_IO_ERR_OOB_SLOT);
    assert(zc_io_ring_stage_tx(&ring, 9999u, sample, sizeof(sample)) == ZC_IO_ERR_OOB_SLOT);
    assert(zc_io_ring_stage_tx(&ring, 0u, huge, ZC_IO_MAX_PKT_BYTES + 1u) == ZC_IO_ERR_PKT_TOO_LARGE);
    assert(zc_io_ring_stage_tx(&ring, 0u, huge, 4096u) == ZC_IO_ERR_PKT_TOO_LARGE);
    assert(zc_io_ring_stage_tx(&ring, 0u, NULL, 16u) == ZC_IO_ERR_INVALID_ARG);
    assert_ring_invariant(&ring);

    /* Exact boundary acceptance: 0-byte packet and 1500-byte packet */
    assert(zc_io_ring_stage_tx(&ring, 0u, NULL, 0u) == ZC_IO_OK);
    assert(ring.slot_state[0] == ZC_IO_STAGED);
    assert(ring.pkt_lens[0] == 0u);

    assert(zc_io_ring_stage_tx(&ring, 1u, huge, ZC_IO_MAX_PKT_BYTES) == ZC_IO_OK);
    assert(ring.slot_state[1] == ZC_IO_STAGED);
    assert(ring.pkt_lens[1] == ZC_IO_MAX_PKT_BYTES);

    assert(zc_io_ring_stage_tx(&ring, 5u, sample, sizeof(sample)) == ZC_IO_OK);
    assert(ring.slot_state[5] == ZC_IO_STAGED);
    assert(zc_io_ring_count_staged(&ring) == 3u);
    assert_ring_invariant(&ring);

    /* Double-staging a STAGED slot must be rejected without clobbering payload */
    assert(zc_io_ring_stage_tx(&ring, 5u, poison, sizeof(poison)) == ZC_IO_ERR_SLOT_STAGED);
    assert(memcmp(ring.pkts[5], sample, sizeof(sample)) == 0);
    assert(zc_io_ring_reclaim_slot(&ring, 5u) == ZC_IO_ERR_SLOT_STAGED);

    /* Submit batch: STAGED -> IN_FLIGHT */
    uint32_t submitted_slots[ZC_IO_MAX_BATCH];
    uint32_t submitted_count = 0u;
    assert(zc_io_ring_begin_submit_staged(&ring, submitted_slots, &submitted_count) == ZC_IO_OK);
    assert(submitted_count == 3u);
    assert(submitted_slots[0] == 0u);
    assert(submitted_slots[1] == 1u);
    assert(submitted_slots[2] == 5u);
    assert(ring.in_flight == 3u);
    assert_ring_invariant(&ring);
    assert(zc_io_slot_userspace_writable(ring.slot_state[5]) == false);

    /* Core Safety Theorem 2: stage & reclaim on IN_FLIGHT slot MUST be rejected */
    assert(zc_io_ring_stage_tx(&ring, 5u, poison, sizeof(poison)) == ZC_IO_ERR_SLOT_IN_FLIGHT);
    assert(memcmp(ring.pkts[5], sample, sizeof(sample)) == 0);
    assert(zc_io_ring_reclaim_slot(&ring, 5u) == ZC_IO_ERR_SLOT_IN_FLIGHT);
    assert(ring.slot_state[5] == ZC_IO_IN_FLIGHT);
    assert_ring_invariant(&ring);

    /* RX batch cannot overwrite IN_FLIGHT or STAGED slots when ring is saturated */
    {
        static ZcIoBatchRing sat_ring;
        uint32_t dummy_slots[ZC_IO_MAX_BATCH];
        uint32_t dummy_recvd = 99u;
        uint32_t dummy_sys   = 99u;

        assert(zc_io_ring_init(&sat_ring) == ZC_IO_OK);
        for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
            assert(zc_io_ring_stage_tx(&sat_ring, i, sample, sizeof(sample)) == ZC_IO_OK);
        }
        assert(zc_io_ring_recv_batch(&sat_ring, 0, 8u, NULL, &dummy_recvd, &dummy_sys) == ZC_IO_ERR_SLOT_STAGED);
        assert(dummy_recvd == 0u && dummy_sys == 0u);
        assert(zc_io_ring_recv_batch_any_slots(&sat_ring, 0, 8u, dummy_slots, NULL, &dummy_recvd) == ZC_IO_ERR_SLOT_STAGED);
        assert_ring_invariant(&sat_ring);

        assert(zc_io_ring_begin_submit_staged(&sat_ring, NULL, NULL) == ZC_IO_OK);
        assert(sat_ring.in_flight == ZC_IO_MAX_BATCH);
        assert(zc_io_ring_recv_batch(&sat_ring, 0, 8u, NULL, &dummy_recvd, &dummy_sys) == ZC_IO_ERR_SLOT_IN_FLIGHT);
        assert(zc_io_ring_recv_batch_any_slots(&sat_ring, 0, 8u, dummy_slots, NULL, &dummy_recvd) == ZC_IO_ERR_SLOT_IN_FLIGHT);
        assert(sat_ring.in_flight == ZC_IO_MAX_BATCH);
        assert_ring_invariant(&sat_ring);
        assert(zc_io_ring_complete_all(&sat_ring) == ZC_IO_OK);
        assert(zc_io_ring_close(&sat_ring) == ZC_IO_OK);
    }

    /* Core Safety Theorem 3: close with in_flight > 0 MUST be rejected */
    assert(zc_io_ring_close(&ring) == ZC_IO_ERR_IN_FLIGHT_OPEN);
    assert(ring.region_open == true);

    /* Complete slot 5 individually -> in_flight drops 3 -> 2, close still rejected */
    assert(zc_io_ring_complete_one(&ring, 5u) == ZC_IO_OK);
    assert(ring.slot_state[5] == ZC_IO_COMPLETED);
    assert(ring.in_flight == 2u);
    assert_ring_invariant(&ring);
    assert(zc_io_ring_complete_one(&ring, 5u) == ZC_IO_ERR_INVALID_ARG);
    assert(zc_io_ring_close(&ring) == ZC_IO_ERR_IN_FLIGHT_OPEN);

    /* Reclaim completed slot 5 -> IDLE, and re-stage directly on IDLE */
    assert(zc_io_ring_reclaim_slot(&ring, 5u) == ZC_IO_OK);
    assert(ring.slot_state[5] == ZC_IO_IDLE);
    assert(zc_io_ring_stage_tx(&ring, 5u, poison, sizeof(poison)) == ZC_IO_OK);
    assert(ring.slot_state[5] == ZC_IO_STAGED);
    assert_ring_invariant(&ring);

    /* Drain remaining IN_FLIGHT slots via complete_all */
    assert(zc_io_ring_complete_all(&ring) == ZC_IO_OK);
    assert(ring.in_flight == 0u);
    assert(ring.slot_state[0] == ZC_IO_COMPLETED);
    assert(ring.slot_state[1] == ZC_IO_COMPLETED);
    assert(ring.slot_state[5] == ZC_IO_STAGED); /* complete_all leaves STAGED untouched */
    assert_ring_invariant(&ring);

    /* Re-staging directly on a COMPLETED slot (UserspaceWritable) succeeds */
    assert(zc_io_ring_stage_tx(&ring, 0u, sample, sizeof(sample)) == ZC_IO_OK);
    assert(ring.slot_state[0] == ZC_IO_STAGED);
    assert_ring_invariant(&ring);

    /* Structured region close succeeds once in_flight == 0 */
    assert(zc_io_ring_close(&ring) == ZC_IO_OK);
    assert(ring.region_open == false);

    /* Closed region is terminal: every subsequent op returns ZC_IO_ERR_CLOSED */
    assert(zc_io_ring_stage_tx(&ring, 2u, sample, sizeof(sample)) == ZC_IO_ERR_CLOSED);
    assert(zc_io_ring_begin_submit_staged(&ring, NULL, NULL) == ZC_IO_ERR_CLOSED);
    assert(zc_io_ring_complete_one(&ring, 0u) == ZC_IO_ERR_CLOSED);
    assert(zc_io_ring_complete_all(&ring) == ZC_IO_ERR_CLOSED);
    assert(zc_io_ring_reclaim_slot(&ring, 0u) == ZC_IO_ERR_CLOSED);
    assert(zc_io_ring_close(&ring) == ZC_IO_ERR_CLOSED);

    /* Exact ceilDiv checks mirroring Lean 4 */
    assert(zc_io_ceil_div_u64(0u, 64u) == 0u);
    assert(zc_io_ceil_div_u64(1u, 64u) == 1u);
    assert(zc_io_ceil_div_u64(64u, 64u) == 1u);
    assert(zc_io_ceil_div_u64(65u, 64u) == 2u);
    assert(zc_io_ceil_div_u64(12800u, 64u) == 200u);
    assert(zc_io_ceil_div_u64(12800u, 32u) == 400u);

    /* Clean optional io_uring availability probe */
    int probe_errno = 0;
    ZcIoUringProbeStatus probe_st = zc_io_probe_io_uring(&probe_errno);

    /* Stack-allocated structured ring alignment & lexical-exit check */
    {
        ZcIoBatchRing stack_ring;
        assert(((uintptr_t)&stack_ring.pkts[0][0] % 64u) == 0u);
        assert(zc_io_ring_init(&stack_ring) == ZC_IO_OK);
        assert(zc_io_ring_stage_tx(&stack_ring, 63u, sample, sizeof(sample)) == ZC_IO_OK);
        assert(zc_io_ring_begin_submit_staged(&stack_ring, NULL, NULL) == ZC_IO_OK);
        assert(zc_io_ring_close(&stack_ring) == ZC_IO_ERR_IN_FLIGHT_OPEN);
        assert(zc_io_ring_complete_one(&stack_ring, 63u) == ZC_IO_OK);
        assert(zc_io_ring_close(&stack_ring) == ZC_IO_OK);
    }

    printf("[PASS] Suite 1: State-machine, OOB/oversize/IN_FLIGHT guards, structured close\n");
    printf("       Linux SYS_io_uring_setup probe: %s (errno=%d)\n",
           zc_io_uring_probe_str(probe_st), probe_errno);
}

/* =========================================================================
 * Suite 2: Real OS Loopback UDP Correctness (sendmmsg / recvmmsg)
 * ========================================================================= */

static void suite_2_loopback_udp_correctness(void) {
    static ZcIoBatchRing tx_ring;
    static ZcIoBatchRing rx_ring;
    static uint8_t       expected_pkts[ZC_IO_MAX_BATCH][ZC_IO_MAX_PKT_BYTES];
    static uint16_t      expected_lens[ZC_IO_MAX_BATCH];
    static bool          seen[ZC_IO_MAX_BATCH];

    zc_io_sock_t tx_fd = ZC_IO_SOCK_INVALID;
    zc_io_sock_t rx_fd = ZC_IO_SOCK_INVALID;
    struct sockaddr_in rx_addr;
    create_loopback_udp_pair(&tx_fd, &rx_fd, &rx_addr);

    assert(zc_io_ring_init(&tx_ring) == ZC_IO_OK);
    assert(zc_io_ring_init(&rx_ring) == ZC_IO_OK);

    /* Empty socket recvmmsg returns 0 packets cleanly in 1 syscall */
    uint16_t empty_lens[ZC_IO_MAX_BATCH];
    uint32_t empty_recvd = 99u;
    uint32_t empty_sys   = 0u;
    assert(zc_io_ring_recv_batch(&rx_ring, rx_fd, 8u, empty_lens, &empty_recvd, &empty_sys) == ZC_IO_OK);
    assert(empty_recvd == 0u);
    assert(empty_sys == 1u);
    assert(rx_ring.in_flight == 0u);
    assert_ring_invariant(&rx_ring);

    /* Submitting 0 staged packets makes 0 syscalls and returns OK */
    uint32_t zero_sent = 99u;
    uint32_t zero_sys  = 99u;
    assert(zc_io_ring_submit_tx_batch(
               &tx_ring, tx_fd,
               (const struct sockaddr *)&rx_addr,
               (socklen_t)sizeof(rx_addr),
               &zero_sent, &zero_sys) == ZC_IO_OK);
    assert(zero_sent == 0u && zero_sys == 0u);

    /* Invalid syscall wrapper arguments rejected cleanly */
    assert(zc_io_ring_recv_batch(&rx_ring, rx_fd, 0u, NULL, NULL, NULL) == ZC_IO_ERR_INVALID_ARG);
    assert(zc_io_ring_recv_batch(&rx_ring, rx_fd, ZC_IO_MAX_BATCH + 1u, NULL, NULL, NULL) == ZC_IO_ERR_INVALID_ARG);
    assert(zc_io_ring_submit_tx_batch(&tx_ring, ZC_IO_SOCK_INVALID,
                                      (const struct sockaddr *)&rx_addr,
                                      (socklen_t)sizeof(rx_addr),
                                      NULL, NULL) == ZC_IO_ERR_INVALID_ARG);
    assert(zc_io_ring_submit_tx_batch(&tx_ring, tx_fd, NULL,
                                      (socklen_t)sizeof(rx_addr),
                                      NULL, NULL) == ZC_IO_ERR_INVALID_ARG);

    /* 0-byte UDP datagram end-to-end TX/RX over real sendmmsg/recvmmsg */
    {
        uint32_t z_sent = 0u, z_tx_sys = 0u, z_got = 0u, z_rx_sys = 0u;
        uint16_t z_lens[1] = { 999u };
        assert(zc_io_ring_stage_tx(&tx_ring, 0u, NULL, 0u) == ZC_IO_OK);
        assert(zc_io_ring_submit_tx_batch(
                   &tx_ring, tx_fd,
                   (const struct sockaddr *)&rx_addr,
                   (socklen_t)sizeof(rx_addr),
                   &z_sent, &z_tx_sys) == ZC_IO_OK);
        assert(z_sent == 1u && z_tx_sys == 1u);
        for (uint32_t attempt = 0u; attempt < 32u && z_got == 0u; ++attempt) {
            assert(zc_io_ring_recv_batch(&rx_ring, rx_fd, 1u, z_lens, &z_got, &z_rx_sys) == ZC_IO_OK);
            if (z_got == 0u) {
                (void)wait_fd_readable(rx_fd, 100);
            }
        }
        assert(z_got == 1u && z_lens[0] == 0u && rx_ring.pkt_lens[0] == 0u);
        assert(zc_io_ring_reclaim_slot(&tx_ring, 0u) == ZC_IO_OK);
        assert(zc_io_ring_reclaim_slot(&rx_ring, 0u) == ZC_IO_OK);
    }

    /* Real OS syscall error rollback with a pre-existing IN_FLIGHT slot:
     * slot 60 stays IN_FLIGHT; failed TX slots roll back IN_FLIGHT -> STAGED;
     * failed RX slots roll back IN_FLIGHT -> IDLE; in_flight stays exact. */
    {
        uint8_t payload[32];
        memset(payload, 0x3C, sizeof(payload));
        assert(zc_io_ring_stage_tx(&tx_ring, 60u, payload, sizeof(payload)) == ZC_IO_OK);
        assert(zc_io_ring_begin_submit_staged(&tx_ring, NULL, NULL) == ZC_IO_OK);
        assert(tx_ring.in_flight == 1u);
        assert(zc_io_ring_stage_tx(&tx_ring, 1u, payload, sizeof(payload)) == ZC_IO_OK);
        assert(zc_io_ring_stage_tx(&tx_ring, 2u, payload, sizeof(payload)) == ZC_IO_OK);

        /* Closed socket triggers real EBADF on sendmmsg/sendto and recvmmsg/recvfrom */
        int bad_fd = socket(AF_INET, SOCK_DGRAM, 0);
        assert(bad_fd >= 0);
        assert(close(bad_fd) == 0);

        uint32_t err_sent = 99u, err_tx_sys = 0u;
        assert(zc_io_ring_submit_tx_batch(
                   &tx_ring, bad_fd,
                   (const struct sockaddr *)&rx_addr,
                   (socklen_t)sizeof(rx_addr),
                   &err_sent, &err_tx_sys) == ZC_IO_ERR_SYSCALL);
        assert(err_sent == 0u && err_tx_sys == 1u);
        assert(tx_ring.slot_state[60] == ZC_IO_IN_FLIGHT);
        assert(tx_ring.slot_state[1]  == ZC_IO_STAGED);
        assert(tx_ring.slot_state[2]  == ZC_IO_STAGED);
        assert(tx_ring.in_flight == 1u);
        assert_ring_invariant(&tx_ring);

        /* RX error skips STAGED slots 1..2 and IN_FLIGHT slot 60, choosing
         * writable slots {0, 3, 4, 5}, failing on bad_fd (EBADF), and rolling
         * {0, 3, 4, 5} back to IDLE while keeping in_flight == 1 intact! */
        uint32_t err_recvd = 99u, err_rx_sys = 0u;
        assert(zc_io_ring_recv_batch(&tx_ring, bad_fd, 4u, NULL, &err_recvd, &err_rx_sys) == ZC_IO_ERR_SYSCALL);
        assert(err_recvd == 0u && err_rx_sys == 1u);
        assert(tx_ring.slot_state[0]  == ZC_IO_IDLE);
        assert(tx_ring.slot_state[1]  == ZC_IO_STAGED);
        assert(tx_ring.slot_state[2]  == ZC_IO_STAGED);
        assert(tx_ring.slot_state[3]  == ZC_IO_IDLE);
        assert(tx_ring.slot_state[4]  == ZC_IO_IDLE);
        assert(tx_ring.slot_state[5]  == ZC_IO_IDLE);
        assert(tx_ring.slot_state[60] == ZC_IO_IN_FLIGHT);
        assert(tx_ring.in_flight == 1u);
        assert_ring_invariant(&tx_ring);

        /* Complete slot 60 and drain staged slots 1 & 2 on the real tx_fd */
        assert(zc_io_ring_complete_one(&tx_ring, 60u) == ZC_IO_OK);
        assert(tx_ring.in_flight == 0u);
        assert(zc_io_ring_reclaim_slot(&tx_ring, 60u) == ZC_IO_OK);
        uint32_t recov_sent = 0u, recov_sys = 0u;
        assert(zc_io_ring_submit_tx_batch(
                   &tx_ring, tx_fd,
                   (const struct sockaddr *)&rx_addr,
                   (socklen_t)sizeof(rx_addr),
                   &recov_sent, &recov_sys) == ZC_IO_OK);
        assert(recov_sent == 2u);
        assert(tx_ring.slot_state[1] == ZC_IO_COMPLETED);
        assert(tx_ring.slot_state[2] == ZC_IO_COMPLETED);
        assert(zc_io_ring_reclaim_slot(&tx_ring, 1u) == ZC_IO_OK);
        assert(zc_io_ring_reclaim_slot(&tx_ring, 2u) == ZC_IO_OK);

        /* Drain those 2 recovery packets from rx_fd, then verify RX EBADF rollback */
        uint32_t drain_total = 0u;
        for (uint32_t attempt = 0u; attempt < 32u && drain_total < 2u; ++attempt) {
            uint32_t got = 0u;
            assert(zc_io_ring_recv_batch(&rx_ring, rx_fd, 2u - drain_total, NULL, &got, NULL) == ZC_IO_OK);
            drain_total += got;
            if (drain_total < 2u) {
                (void)wait_fd_readable(rx_fd, 100);
            }
        }
        assert(drain_total == 2u);
        assert(zc_io_ring_recv_batch(&rx_ring, bad_fd, 4u, NULL, &err_recvd, &err_rx_sys) == ZC_IO_ERR_SYSCALL);
        assert(err_recvd == 0u && err_rx_sys == 1u);
        assert(rx_ring.in_flight == 0u);
        assert_ring_invariant(&rx_ring);
        for (uint32_t i = 0u; i < 4u; ++i) {
            assert(rx_ring.slot_state[i] == ZC_IO_IDLE);
        }
    }

    /* Real kernel partial-batch backpressure (AF_UNIX SOCK_DGRAM | SOCK_NONBLOCK):
     * verifies partial send (0 < sent < 64) + EAGAIN rollback (IN_FLIGHT -> STAGED)
     * + connected-socket TX (dest_addr == NULL, addr_len == 0) + retry to 100% parity! */
#if defined(__linux__)
    {
        static ZcIoBatchRing bp_tx;
        static ZcIoBatchRing bp_rx;
        int sv[2] = { -1, -1 };
        assert(socketpair(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0, sv) == 0);
        int small_buf = 4096;
        (void)setsockopt(sv[0], SOL_SOCKET, SO_SNDBUF, &small_buf, (socklen_t)sizeof(small_buf));
        (void)setsockopt(sv[1], SOL_SOCKET, SO_RCVBUF, &small_buf, (socklen_t)sizeof(small_buf));

        assert(zc_io_ring_init(&bp_tx) == ZC_IO_OK);
        assert(zc_io_ring_init(&bp_rx) == ZC_IO_OK);
        memset(seen, 0, sizeof(seen));

        const uint32_t bp_len = 1400u;
        for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
            build_test_packet(expected_pkts[i], 888u, i, bp_len);
            assert(zc_io_ring_stage_tx(&bp_tx, i, expected_pkts[i], bp_len) == ZC_IO_OK);
        }

        uint32_t first_sent = 0u, first_sys = 0u;
        ZcIoStatus first_st = zc_io_ring_submit_tx_batch(
            &bp_tx, sv[0], NULL, 0, &first_sent, &first_sys);
        assert(first_st == ZC_IO_ERR_SYSCALL);
        assert(first_sent > 0u && first_sent < ZC_IO_MAX_BATCH);
        assert(bp_tx.in_flight == 0u);
        assert_ring_invariant(&bp_tx);
        for (uint32_t i = 0u; i < first_sent; ++i) {
            assert(bp_tx.slot_state[i] == ZC_IO_COMPLETED);
        }
        for (uint32_t i = first_sent; i < ZC_IO_MAX_BATCH; ++i) {
            assert(bp_tx.slot_state[i] == ZC_IO_STAGED);
        }

        /* Alternate RX drain and TX retry until all 64 packets complete with 100% parity */
        uint32_t total_bp_sent = first_sent;
        uint32_t total_bp_rx   = 0u;
        uint32_t rounds_bp     = 0u;
        while (total_bp_rx < ZC_IO_MAX_BATCH) {
            assert(++rounds_bp < 256u);
            uint16_t bp_lens[ZC_IO_MAX_BATCH];
            uint32_t got = 0u;
            assert(zc_io_ring_recv_batch(&bp_rx, sv[1], ZC_IO_MAX_BATCH, bp_lens, &got, NULL) == ZC_IO_OK);
            for (uint32_t k = 0u; k < got; ++k) {
                uint32_t seq = 0u;
                assert(bp_lens[k] == bp_len);
                assert(verify_test_packet(bp_rx.pkts[k], bp_lens[k], 888u, &seq));
                assert(seq < ZC_IO_MAX_BATCH && !seen[seq]);
                assert(memcmp(bp_rx.pkts[k], expected_pkts[seq], bp_len) == 0);
                seen[seq] = true;
            }
            total_bp_rx += got;

            if (total_bp_sent < ZC_IO_MAX_BATCH) {
                uint32_t more_sent = 0u;
                ZcIoStatus st = zc_io_ring_submit_tx_batch(
                    &bp_tx, sv[0], NULL, 0, &more_sent, NULL);
                assert(st == ZC_IO_OK || st == ZC_IO_ERR_SYSCALL);
                assert(bp_tx.in_flight == 0u);
                assert_ring_invariant(&bp_tx);
                total_bp_sent += more_sent;
            }
        }
        assert(total_bp_sent == ZC_IO_MAX_BATCH);
        assert(total_bp_rx == ZC_IO_MAX_BATCH);
        for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
            assert(seen[i]);
            assert(bp_tx.slot_state[i] == ZC_IO_COMPLETED);
        }
        assert(zc_io_ring_close(&bp_tx) == ZC_IO_OK);
        assert(zc_io_ring_close(&bp_rx) == ZC_IO_OK);
        (void)close(sv[0]);
        (void)close(sv[1]);
        printf("       partial-batch rollback: first_sent=%u/%u -> rolled back %u STAGED -> 64/64 bit-exact\n",
               first_sent, ZC_IO_MAX_BATCH, ZC_IO_MAX_BATCH - first_sent);
    }
#endif

    /* Sparse non-contiguous slot staging ({0, 5, 19, 63}) over real sendmmsg/recvmmsg */
    {
        const uint32_t sparse_slots[4] = { 0u, 5u, 19u, 63u };
        uint32_t sparse_sent = 0u, sparse_tx_sys = 0u;
        uint16_t sparse_lens[4];
        uint32_t sparse_got = 0u, sparse_rx_sys = 0u;
        for (uint32_t k = 0u; k < 4u; ++k) {
            build_test_packet(expected_pkts[k], 777u, k, 128u + k * 64u);
            expected_lens[k] = (uint16_t)(128u + k * 64u);
            assert(zc_io_ring_stage_tx(&tx_ring, sparse_slots[k], expected_pkts[k], expected_lens[k]) == ZC_IO_OK);
        }
        assert(zc_io_ring_submit_tx_batch(
                   &tx_ring, tx_fd,
                   (const struct sockaddr *)&rx_addr,
                   (socklen_t)sizeof(rx_addr),
                   &sparse_sent, &sparse_tx_sys) == ZC_IO_OK);
        assert(sparse_sent == 4u);
#if ZC_IO_HAVE_MMSG
        assert(sparse_tx_sys == 1u);
#else
        assert(sparse_tx_sys == 4u);
#endif
        uint32_t total_sparse_rx = 0u;
        memset(seen, 0, sizeof(seen));
        for (uint32_t attempt = 0u; attempt < 32u && total_sparse_rx < 4u; ++attempt) {
            assert(zc_io_ring_recv_batch(&rx_ring, rx_fd, 4u - total_sparse_rx,
                                         sparse_lens, &sparse_got, &sparse_rx_sys) == ZC_IO_OK);
            for (uint32_t k = 0u; k < sparse_got; ++k) {
                uint32_t seq = 0u;
                assert(verify_test_packet(rx_ring.pkts[k], sparse_lens[k], 777u, &seq));
                assert(seq < 4u && !seen[seq]);
                assert(sparse_lens[k] == expected_lens[seq]);
                assert(memcmp(rx_ring.pkts[k], expected_pkts[seq], sparse_lens[k]) == 0);
                seen[seq] = true;
            }
            total_sparse_rx += sparse_got;
            if (total_sparse_rx < 4u) {
                (void)wait_fd_readable(rx_fd, 100);
            }
        }
        assert(total_sparse_rx == 4u);
        for (uint32_t k = 0u; k < 4u; ++k) {
            assert(seen[k]);
            assert(zc_io_ring_reclaim_slot(&tx_ring, sparse_slots[k]) == ZC_IO_OK);
        }
    }

    const uint32_t batch_sizes[] = { 1u, 7u, 32u, 64u };
    const size_t n_batches = sizeof(batch_sizes) / sizeof(batch_sizes[0]);

    for (size_t bi = 0u; bi < n_batches; ++bi) {
        uint32_t batch_n  = batch_sizes[bi];
        uint32_t batch_id = 1000u + (uint32_t)bi;
        memset(seen, 0, sizeof(seen));

        /* Stage `batch_n` uniquely checksummed packets of varying sizes (up to 1500 B) */
        for (uint32_t i = 0u; i < batch_n; ++i) {
            uint32_t plen = (i + 1u == batch_n && batch_n == 64u)
                                ? ZC_IO_MAX_PKT_BYTES
                                : (64u + ((i * 197u + batch_n * 13u) % 1300u));
            build_test_packet(expected_pkts[i], batch_id, i, plen);
            expected_lens[i] = (uint16_t)plen;
            assert(zc_io_ring_stage_tx(&tx_ring, i, expected_pkts[i], plen) == ZC_IO_OK);
        }
        assert_ring_invariant(&tx_ring);

        /* Submit entire batch with real sendmmsg() */
        uint32_t sent     = 0u;
        uint32_t tx_sys   = 0u;
        assert(zc_io_ring_submit_tx_batch(
                   &tx_ring, tx_fd,
                   (const struct sockaddr *)&rx_addr,
                   (socklen_t)sizeof(rx_addr),
                   &sent, &tx_sys) == ZC_IO_OK);
        assert(sent == batch_n);
        assert(tx_ring.in_flight == 0u);
        assert_ring_invariant(&tx_ring);

#if ZC_IO_HAVE_MMSG
        /* Exact syscall reduction: 1 sendmmsg() syscall for all `batch_n` packets! */
        assert(tx_sys == 1u);
#else
        assert(tx_sys == batch_n);
#endif

        /* Receive batch via real recvmmsg() and verify 100% bit-exact payload parity */
        uint32_t total_rx = 0u;
        uint32_t rx_sys_total = 0u;
        for (uint32_t attempt = 0u; attempt < 64u && total_rx < batch_n; ++attempt) {
            uint16_t out_lens[ZC_IO_MAX_BATCH];
            uint32_t got = 0u;
            uint32_t rsys = 0u;
            uint32_t want = batch_n - total_rx;
            assert(zc_io_ring_recv_batch(&rx_ring, rx_fd, want, out_lens, &got, &rsys) == ZC_IO_OK);
            assert(rx_ring.in_flight == 0u);
            assert_ring_invariant(&rx_ring);
            rx_sys_total += rsys;

            for (uint32_t k = 0u; k < got; ++k) {
                uint32_t seq = 0u;
                assert(rx_ring.slot_state[k] == ZC_IO_COMPLETED);
                assert(rx_ring.pkt_lens[k] == out_lens[k]);
                assert(verify_test_packet(rx_ring.pkts[k], out_lens[k], batch_id, &seq));
                assert(seq < batch_n);
                assert(!seen[seq]);
                assert(out_lens[k] == expected_lens[seq]);
                assert(memcmp(rx_ring.pkts[k], expected_pkts[seq], out_lens[k]) == 0);
                seen[seq] = true;
            }
            total_rx += got;
            if (total_rx < batch_n) {
                (void)wait_fd_readable(rx_fd, 100);
            }
        }
        assert(total_rx == batch_n);
        for (uint32_t i = 0u; i < batch_n; ++i) {
            assert(seen[i]);
        }

        printf("       batch=%2u: sent=%2u (%u tx syscall), recvd=%2u (%u rx syscall) — 100%% bit-exact\n",
               batch_n, sent, tx_sys, total_rx, rx_sys_total);
    }

    assert(zc_io_ring_close(&tx_ring) == ZC_IO_OK);
    assert(zc_io_ring_close(&rx_ring) == ZC_IO_OK);
    (void)close(tx_fd);
    (void)close(rx_fd);

    printf("[PASS] Suite 2: Real OS loopback UDP sendmmsg/recvmmsg bit-exact parity & syscall reduction\n");
}

/* =========================================================================
 * Suite 2b: Interleaved Single-Ring TX + RX (Zero Low-Slot Collisions)
 * ========================================================================= */

static void suite_2b_interleaved_single_ring_tx_rx(void) {
    static ZcIoBatchRing io_ring;
    static uint8_t       tx_pkts[4][ZC_IO_MAX_PKT_BYTES];
    static uint16_t      tx_lens[4];
    static uint8_t       rx_expected[4][ZC_IO_MAX_PKT_BYTES];
    static uint16_t      rx_exp_lens[4];
    bool                 seen[4];

    zc_io_sock_t tx_fd = ZC_IO_SOCK_INVALID;
    zc_io_sock_t rx_fd = ZC_IO_SOCK_INVALID;
    struct sockaddr_in rx_addr;
    create_loopback_udp_pair(&tx_fd, &rx_fd, &rx_addr);

    assert(zc_io_ring_init(&io_ring) == ZC_IO_OK);

    /* 1. Stage 4 TX packets in low slots 0..3 of io_ring. */
    for (uint32_t i = 0u; i < 4u; ++i) {
        tx_lens[i] = (uint16_t)(100u + i * 32u);
        build_test_packet(tx_pkts[i], 2026u, i, tx_lens[i]);
        assert(zc_io_ring_stage_tx(&io_ring, i, tx_pkts[i], tx_lens[i]) == ZC_IO_OK);
    }
    assert(zc_io_ring_count_staged(&io_ring) == 4u);
    assert(io_ring.in_flight == 0u);
    assert_ring_invariant(&io_ring);

    /* Send 4 incoming UDP packets to rx_fd from tx_fd (simulating peer traffic). */
    for (uint32_t i = 0u; i < 4u; ++i) {
        rx_exp_lens[i] = (uint16_t)(200u + i * 48u);
        build_test_packet(rx_expected[i], 3030u, i, rx_exp_lens[i]);
        ssize_t s = sendto(tx_fd, rx_expected[i], rx_exp_lens[i], 0,
                           (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr));
        assert(s == (ssize_t)rx_exp_lens[i]);
    }

    /* Receive into the SAME io_ring via zc_io_ring_recv_batch_any_slots:
     * MUST skip STAGED slots 0..3 and land in free slots 4..7! */
    memset(seen, 0, sizeof(seen));
    bool     rx_slot_active[ZC_IO_MAX_BATCH];
    uint32_t rx_slot_seq[ZC_IO_MAX_BATCH];
    uint16_t rx_slot_len[ZC_IO_MAX_BATCH];
    memset(rx_slot_active, 0, sizeof(rx_slot_active));
    memset(rx_slot_seq, 0, sizeof(rx_slot_seq));
    memset(rx_slot_len, 0, sizeof(rx_slot_len));
    uint32_t total_got = 0u;
    for (uint32_t attempt = 0u; attempt < 32u && total_got < 4u; ++attempt) {
        uint32_t chosen_slots[4] = { 99u, 99u, 99u, 99u };
        uint16_t got_lens[4]     = { 0u, 0u, 0u, 0u };
        uint32_t got             = 0u;
        assert(zc_io_ring_recv_batch_any_slots(
                   &io_ring, rx_fd, 4u - total_got, chosen_slots, got_lens, &got) == ZC_IO_OK);
        assert(io_ring.in_flight == 0u);
        assert_ring_invariant(&io_ring);

        /* Any previously active RX slot reset to IDLE as an unused candidate is no longer active. */
        for (uint32_t s = 4u; s < 8u; ++s) {
            if (io_ring.slot_state[s] != ZC_IO_COMPLETED) {
                rx_slot_active[s] = false;
            }
        }
        for (uint32_t k = 0u; k < got; ++k) {
            uint32_t slot = chosen_slots[k];
            uint32_t seq  = 0u;
            assert(slot >= 4u && slot <= 7u);
            assert(io_ring.slot_state[slot] == ZC_IO_COMPLETED);
            assert(io_ring.pkt_lens[slot] == got_lens[k]);
            assert(verify_test_packet(io_ring.pkts[slot], got_lens[k], 3030u, &seq));
            assert(seq < 4u && !seen[seq]);
            assert(got_lens[k] == rx_exp_lens[seq]);
            assert(memcmp(io_ring.pkts[slot], rx_expected[seq], got_lens[k]) == 0);
            seen[seq]            = true;
            rx_slot_active[slot] = true;
            rx_slot_seq[slot]    = seq;
            rx_slot_len[slot]    = got_lens[k];
        }
        total_got += got;
        if (total_got < 4u) {
            (void)wait_fd_readable(rx_fd, 100);
        }
    }
    assert(total_got == 4u);
    uint32_t active_rx_slots = 0u;
    for (uint32_t slot = 4u; slot < 8u; ++slot) {
        if (rx_slot_active[slot]) {
            active_rx_slots++;
        }
    }
    assert(active_rx_slots >= 1u);
    for (uint32_t i = 0u; i < 4u; ++i) {
        assert(seen[i]);
        /* Staged TX slots 0..3 MUST remain untouched and bit-exact! */
        assert(io_ring.slot_state[i] == ZC_IO_STAGED);
        assert(io_ring.pkt_lens[i] == tx_lens[i]);
        assert(memcmp(io_ring.pkts[i], tx_pkts[i], tx_lens[i]) == 0);
    }

    /* Now submit the staged TX slots 0..3 from the same ring and verify delivery!
     * Previously received RX payloads in active COMPLETED slots (>= 4) must remain intact! */
    uint32_t sent = 0u, tx_sys = 0u;
    assert(zc_io_ring_submit_tx_batch(
               &io_ring, tx_fd,
               (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr),
               &sent, &tx_sys) == ZC_IO_OK);
    assert(sent == 4u);
    assert(io_ring.in_flight == 0u);
    assert_ring_invariant(&io_ring);
    for (uint32_t slot = 4u; slot < 8u; ++slot) {
        if (!rx_slot_active[slot]) {
            continue;
        }
        uint32_t seq = 0u;
        assert(io_ring.slot_state[slot] == ZC_IO_COMPLETED);
        assert(io_ring.pkt_lens[slot] == rx_slot_len[slot]);
        assert(verify_test_packet(io_ring.pkts[slot], io_ring.pkt_lens[slot], 3030u, &seq));
        assert(seq == rx_slot_seq[slot]);
        assert(io_ring.pkt_lens[slot] == rx_exp_lens[seq]);
        assert(memcmp(io_ring.pkts[slot], rx_expected[seq], io_ring.pkt_lens[slot]) == 0);
    }

    /* Reclaim 0..3, drain those 4 TX packets back into 0..3 (low slots writable again!). */
    for (uint32_t i = 0u; i < 4u; ++i) {
        assert(io_ring.slot_state[i] == ZC_IO_COMPLETED);
        assert(zc_io_ring_reclaim_slot(&io_ring, i) == ZC_IO_OK);
    }
    memset(seen, 0, sizeof(seen));
    total_got = 0u;
    for (uint32_t attempt = 0u; attempt < 32u && total_got < 4u; ++attempt) {
        uint16_t got_lens[4];
        uint32_t got = 0u, rsys = 0u;
        assert(zc_io_ring_recv_batch(&io_ring, rx_fd, 4u - total_got, got_lens, &got, &rsys) == ZC_IO_OK);
        for (uint32_t k = 0u; k < got; ++k) {
            uint32_t seq = 0u;
            /* Since 0..3 are writable, packet k lands directly in io_ring.pkts[k]! */
            assert(verify_test_packet(io_ring.pkts[k], got_lens[k], 2026u, &seq));
            assert(seq < 4u && !seen[seq]);
            assert(got_lens[k] == tx_lens[seq]);
            assert(memcmp(io_ring.pkts[k], tx_pkts[seq], got_lens[k]) == 0);
            seen[seq] = true;
        }
        total_got += got;
        if (total_got < 4u) {
            (void)wait_fd_readable(rx_fd, 100);
        }
    }
    assert(total_got == 4u);
    for (uint32_t i = 0u; i < 4u; ++i) {
        assert(seen[i]);
    }

    /* 2. Mixed IN_FLIGHT (slots 0..1) + STAGED (slots 2..3) + RX (slots 4..7) on one ring! */
    assert(zc_io_ring_stage_tx(&io_ring, 0u, tx_pkts[0], tx_lens[0]) == ZC_IO_OK);
    assert(zc_io_ring_stage_tx(&io_ring, 1u, tx_pkts[1], tx_lens[1]) == ZC_IO_OK);
    assert(zc_io_ring_begin_submit_staged(&io_ring, NULL, NULL) == ZC_IO_OK);
    assert(io_ring.in_flight == 2u);
    assert(zc_io_ring_stage_tx(&io_ring, 2u, tx_pkts[2], tx_lens[2]) == ZC_IO_OK);
    assert(zc_io_ring_stage_tx(&io_ring, 3u, tx_pkts[3], tx_lens[3]) == ZC_IO_OK);

    for (uint32_t i = 0u; i < 4u; ++i) {
        ssize_t s = sendto(tx_fd, rx_expected[i], rx_exp_lens[i], 0,
                           (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr));
        assert(s == (ssize_t)rx_exp_lens[i]);
    }
    memset(seen, 0, sizeof(seen));
    total_got = 0u;
    for (uint32_t attempt = 0u; attempt < 32u && total_got < 4u; ++attempt) {
        uint32_t chosen_slots[4];
        uint16_t got_lens[4];
        uint32_t got = 0u, rsys = 0u;
        assert(zc_io_ring_recv_batch_ex(
                   &io_ring, rx_fd, 4u - total_got, chosen_slots, got_lens, &got, &rsys) == ZC_IO_OK);
        /* Pre-existing in_flight == 2 MUST be preserved exactly! */
        assert(io_ring.in_flight == 2u);
        assert_ring_invariant(&io_ring);
        for (uint32_t k = 0u; k < got; ++k) {
            uint32_t slot = chosen_slots[k];
            uint32_t seq  = 0u;
            assert(slot >= 4u && slot <= 7u);
            assert(verify_test_packet(io_ring.pkts[slot], got_lens[k], 3030u, &seq));
            assert(seq < 4u && !seen[seq]);
            seen[seq] = true;
        }
        total_got += got;
        if (total_got < 4u) {
            (void)wait_fd_readable(rx_fd, 100);
        }
    }
    assert(total_got == 4u);
    assert(io_ring.slot_state[0] == ZC_IO_IN_FLIGHT);
    assert(io_ring.slot_state[1] == ZC_IO_IN_FLIGHT);
    assert(io_ring.slot_state[2] == ZC_IO_STAGED);
    assert(io_ring.slot_state[3] == ZC_IO_STAGED);
    assert(io_ring.in_flight == 2u);
    assert_ring_invariant(&io_ring);

    /* Submit STAGED 2..3 while 0..1 stay IN_FLIGHT -> in_flight returns to 2u. */
    assert(zc_io_ring_submit_tx_batch(
               &io_ring, tx_fd,
               (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr),
               &sent, &tx_sys) == ZC_IO_OK);
    assert(sent == 2u);
    assert(io_ring.in_flight == 2u);
    assert(io_ring.slot_state[0] == ZC_IO_IN_FLIGHT);
    assert(io_ring.slot_state[1] == ZC_IO_IN_FLIGHT);
    assert(io_ring.slot_state[2] == ZC_IO_COMPLETED);
    assert(io_ring.slot_state[3] == ZC_IO_COMPLETED);
    assert_ring_invariant(&io_ring);

    /* 3. Near-full ring (slots 0..61 non-writable, only 62..63 IDLE): request 8 -> uses 62..63! */
    for (uint32_t i = 2u; i < 62u; ++i) {
        assert(zc_io_ring_stage_tx(&io_ring, i, tx_pkts[0], tx_lens[0]) == ZC_IO_OK);
    }
    assert(zc_io_ring_reclaim_slot(&io_ring, 62u) == ZC_IO_OK);
    assert(zc_io_ring_reclaim_slot(&io_ring, 63u) == ZC_IO_OK);
    uint32_t tail_slots[8] = { 0u };
    uint16_t tail_lens[8]  = { 0u };
    uint32_t tail_got      = 0u;
    uint32_t tail_total    = 0u;
    bool     tail_seen[4]  = { false, false, false, false };
    for (uint32_t attempt = 0u; attempt < 32u && tail_total < 2u; ++attempt) {
        assert(zc_io_ring_recv_batch_any_slots(
                   &io_ring, rx_fd, 8u, tail_slots, tail_lens, &tail_got) == ZC_IO_OK);
        assert(io_ring.in_flight == 2u);
        assert_ring_invariant(&io_ring);
        for (uint32_t k = 0u; k < tail_got; ++k) {
            uint32_t slot = tail_slots[k];
            uint32_t seq  = 0u;
            assert(slot == 62u || slot == 63u);
            assert(io_ring.slot_state[slot] == ZC_IO_COMPLETED);
            assert(io_ring.pkt_lens[slot] == tail_lens[k]);
            assert(verify_test_packet(io_ring.pkts[slot], tail_lens[k], 2026u, &seq));
            assert((seq == 2u || seq == 3u) && !tail_seen[seq]);
            assert(tail_lens[k] == tx_lens[seq]);
            assert(memcmp(io_ring.pkts[slot], tx_pkts[seq], tail_lens[k]) == 0);
            tail_seen[seq] = true;
        }
        tail_total += tail_got;
        if (tail_total < 2u) {
            (void)wait_fd_readable(rx_fd, 100);
        }
    }
    assert(tail_total == 2u && tail_seen[2] && tail_seen[3]);
    for (uint32_t i = 2u; i < 62u; ++i) {
        assert(io_ring.slot_state[i] == ZC_IO_STAGED);
    }

    /* 4. Fragmented/non-contiguous low slots + legacy zc_io_ring_recv_batch skipping STAGED slots:
     *    Reset ring cleanly, mark {0, 2, 4} STAGED and {1} IN_FLIGHT -> RX lands in {3, 5, 6, 7}. */
    assert(zc_io_ring_complete_all(&io_ring) == ZC_IO_OK);
    assert(zc_io_ring_close(&io_ring) == ZC_IO_OK);
    /* Closed-ring error guards on new helpers. */
    assert(zc_io_ring_recv_batch_any_slots(&io_ring, rx_fd, 4u, tail_slots, tail_lens, &tail_got) == ZC_IO_ERR_CLOSED);
    assert(zc_io_ring_recv_batch_ex(&io_ring, rx_fd, 4u, tail_slots, tail_lens, &tail_got, NULL) == ZC_IO_ERR_CLOSED);
    assert(zc_io_ring_recv_batch_any_slots(NULL, rx_fd, 4u, tail_slots, tail_lens, &tail_got) == ZC_IO_ERR_INVALID_ARG);
    assert(zc_io_ring_recv_batch_any_slots(&io_ring, ZC_IO_SOCK_INVALID, 4u, tail_slots, tail_lens, &tail_got) == ZC_IO_ERR_INVALID_ARG);

    assert(zc_io_ring_init(&io_ring) == ZC_IO_OK);
    assert(zc_io_ring_stage_tx(&io_ring, 1u, tx_pkts[1], tx_lens[1]) == ZC_IO_OK);
    assert(zc_io_ring_begin_submit_staged(&io_ring, NULL, NULL) == ZC_IO_OK);
    assert(zc_io_ring_stage_tx(&io_ring, 0u, tx_pkts[0], tx_lens[0]) == ZC_IO_OK);
    assert(zc_io_ring_stage_tx(&io_ring, 2u, tx_pkts[2], tx_lens[2]) == ZC_IO_OK);
    assert(zc_io_ring_stage_tx(&io_ring, 4u, tx_pkts[3], tx_lens[3]) == ZC_IO_OK);
    assert(io_ring.in_flight == 1u);

    for (uint32_t i = 0u; i < 4u; ++i) {
        ssize_t s = sendto(tx_fd, rx_expected[i], rx_exp_lens[i], 0,
                           (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr));
        assert(s == (ssize_t)rx_exp_lens[i]);
    }
    memset(seen, 0, sizeof(seen));
    total_got = 0u;
    const uint32_t expected_frag[4] = { 3u, 5u, 6u, 7u };
    for (uint32_t attempt = 0u; attempt < 32u && total_got < 4u; ++attempt) {
        uint32_t frag_slots[4] = { 99u, 99u, 99u, 99u };
        uint16_t frag_lens[4]  = { 0u, 0u, 0u, 0u };
        uint32_t got = 0u;
        assert(zc_io_ring_recv_batch_any_slots(
                   &io_ring, rx_fd, 4u - total_got, frag_slots, frag_lens, &got) == ZC_IO_OK);
        assert(io_ring.in_flight == 1u);
        assert_ring_invariant(&io_ring);
        for (uint32_t k = 0u; k < got; ++k) {
            uint32_t slot = frag_slots[k];
            uint32_t seq  = 0u;
            assert(slot == expected_frag[k]);
            assert(verify_test_packet(io_ring.pkts[slot], frag_lens[k], 3030u, &seq));
            assert(seq < 4u && !seen[seq]);
            seen[seq] = true;
        }
        total_got += got;
        if (total_got < 4u) {
            (void)wait_fd_readable(rx_fd, 100);
        }
    }
    assert(total_got == 4u);
    assert(io_ring.slot_state[0] == ZC_IO_STAGED);
    assert(io_ring.slot_state[1] == ZC_IO_IN_FLIGHT);
    assert(io_ring.slot_state[2] == ZC_IO_STAGED);
    assert(io_ring.slot_state[4] == ZC_IO_STAGED);

    /* Legacy zc_io_ring_recv_batch (without out_slots) also skips STAGED/IN_FLIGHT cleanly! */
    {
        ssize_t s = sendto(tx_fd, rx_expected[0], rx_exp_lens[0], 0,
                           (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr));
        assert(s == (ssize_t)rx_exp_lens[0]);
        uint16_t leg_lens[1] = { 0u };
        uint32_t leg_got = 0u;
        for (uint32_t attempt = 0u; attempt < 32u && leg_got == 0u; ++attempt) {
            assert(zc_io_ring_recv_batch(&io_ring, rx_fd, 1u, leg_lens, &leg_got, NULL) == ZC_IO_OK);
            if (leg_got == 0u) {
                (void)wait_fd_readable(rx_fd, 100);
            }
        }
        assert(leg_got == 1u && leg_lens[0] == rx_exp_lens[0]);
        assert(io_ring.slot_state[3] == ZC_IO_COMPLETED);
        assert(memcmp(io_ring.pkts[3], rx_expected[0], leg_lens[0]) == 0);
        assert(io_ring.in_flight == 1u);
    }

    /* Drain remaining IN_FLIGHT slots and close cleanly. */
    assert(zc_io_ring_complete_all(&io_ring) == ZC_IO_OK);
    assert(io_ring.in_flight == 0u);
    assert_ring_invariant(&io_ring);
    assert(zc_io_ring_close(&io_ring) == ZC_IO_OK);

    (void)close(tx_fd);
    (void)close(rx_fd);
    printf("[PASS] Suite 2b: Interleaved single-ring TX+RX (0..3 TX + 4..7 RX, IN_FLIGHT+STAGED+RX, near-full 62..63, fragmented)\n");
}

/* =========================================================================
 * Suite 3: Honest Real-OS Loopback UDP Syscall Benchmark
 * ========================================================================= */

typedef struct BenchResult {
    uint64_t packets;
    uint64_t tx_syscalls;
    uint64_t rx_syscalls;
    uint64_t elapsed_ns;
    uint64_t checksum_acc;
} BenchResult;

static BenchResult run_bench_unbatched(
    zc_io_sock_t              tx_fd,
    zc_io_sock_t              rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  burst_size,
    uint32_t                  payload_bytes
) {
    static uint8_t tx_buf[ZC_IO_MAX_PKT_BYTES];
    static uint8_t rx_buf[ZC_IO_MAX_PKT_BYTES];
    assert(total_pkts % burst_size == 0u);
    uint32_t rounds = total_pkts / burst_size;

    for (uint32_t i = 0u; i < payload_bytes; ++i) {
        tx_buf[i] = (uint8_t)((i * 31u + 7u) & 0xFFu);
    }

    BenchResult res;
    memset(&res, 0, sizeof(res));

    uint64_t t0 = monotonic_ns();
    for (uint32_t r = 0u; r < rounds; ++r) {
        for (uint32_t i = 0u; i < burst_size; ++i) {
            store_u32_le(tx_buf, r * burst_size + i);
            ssize_t s = sendto(tx_fd, tx_buf, payload_bytes, 0,
                               (const struct sockaddr *)rx_addr,
                               (socklen_t)sizeof(*rx_addr));
            assert(s == (ssize_t)payload_bytes);
            res.tx_syscalls++;
        }
        for (uint32_t i = 0u; i < burst_size; ++i) {
            ssize_t n = recvfrom(rx_fd, rx_buf, payload_bytes, 0, NULL, NULL);
            assert(n == (ssize_t)payload_bytes);
            res.rx_syscalls++;
            res.checksum_acc += load_u32_le(rx_buf);
        }
    }
    uint64_t t1 = monotonic_ns();

    res.packets    = total_pkts;
    res.elapsed_ns = (t1 > t0) ? (t1 - t0) : 1u;
    return res;
}

static BenchResult run_bench_batched(
    zc_io_sock_t              tx_fd,
    zc_io_sock_t              rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  batch_size,
    uint32_t                  payload_bytes
) {
    static ZcIoBatchRing tx_ring;
    static ZcIoBatchRing rx_ring;
    static uint8_t       src_pkt[ZC_IO_MAX_PKT_BYTES];

    assert(batch_size >= 1u && batch_size <= ZC_IO_MAX_BATCH);
    assert(total_pkts % batch_size == 0u);
    uint32_t rounds = total_pkts / batch_size;

    for (uint32_t i = 0u; i < payload_bytes; ++i) {
        src_pkt[i] = (uint8_t)((i * 31u + 7u) & 0xFFu);
    }

    assert(zc_io_ring_init(&tx_ring) == ZC_IO_OK);
    assert(zc_io_ring_init(&rx_ring) == ZC_IO_OK);

    BenchResult res;
    memset(&res, 0, sizeof(res));

    uint64_t t0 = monotonic_ns();
    for (uint32_t r = 0u; r < rounds; ++r) {
        for (uint32_t i = 0u; i < batch_size; ++i) {
            store_u32_le(src_pkt, r * batch_size + i);
            assert(zc_io_ring_stage_tx(&tx_ring, i, src_pkt, payload_bytes) == ZC_IO_OK);
        }
        uint32_t sent   = 0u;
        uint32_t tx_sys = 0u;
        assert(zc_io_ring_submit_tx_batch(
                   &tx_ring, tx_fd,
                   (const struct sockaddr *)rx_addr,
                   (socklen_t)sizeof(*rx_addr),
                   &sent, &tx_sys) == ZC_IO_OK);
        assert(sent == batch_size);

        uint32_t got_total   = 0u;
        uint32_t empty_spins = 0u;
        while (got_total < batch_size) {
            uint16_t lens[ZC_IO_MAX_BATCH];
            uint32_t got    = 0u;
            uint32_t rx_sys = 0u;
            assert(zc_io_ring_recv_batch(
                       &rx_ring, rx_fd, batch_size - got_total,
                       lens, &got, &rx_sys) == ZC_IO_OK);
            if (got == 0u) {
                assert(++empty_spins < 100000u);
                if (empty_spins > 64u) {
                    (void)wait_fd_readable(rx_fd, 100);
                }
                continue;
            }
            for (uint32_t k = 0u; k < got; ++k) {
                assert(lens[k] == payload_bytes);
                res.checksum_acc += load_u32_le(rx_ring.pkts[k]);
            }
            got_total += got;
        }
    }
    uint64_t t1 = monotonic_ns();

    res.packets     = total_pkts;
    res.tx_syscalls = tx_ring.tx_syscalls;
    res.rx_syscalls = rx_ring.rx_syscalls;
    res.elapsed_ns  = (t1 > t0) ? (t1 - t0) : 1u;

    assert(zc_io_ring_close(&tx_ring) == ZC_IO_OK);
    assert(zc_io_ring_close(&rx_ring) == ZC_IO_OK);
    return res;
}

static void print_bench_row(const char *label, const BenchResult *r, const BenchResult *base) {
    uint64_t total_sys    = r->tx_syscalls + r->rx_syscalls;
    uint64_t ns_per_pkt   = r->elapsed_ns / r->packets;
    uint64_t speedup_x100 = (base->elapsed_ns * UINT64_C(100)) / r->elapsed_ns;
    uint64_t sys_red_x100 = ((base->tx_syscalls + base->rx_syscalls) * UINT64_C(100)) / total_sys;
    printf("       %-26s | %5" PRIu64 " ns/pkt | %6" PRIu64 " syscalls (TX:%5" PRIu64 " RX:%5" PRIu64 ") | "
           "%2" PRIu64 ".%02" PRIu64 "x faster | %2" PRIu64 ".%02" PRIu64 "x fewer syscalls\n",
           label,
           ns_per_pkt,
           total_sys, r->tx_syscalls, r->rx_syscalls,
           speedup_x100 / UINT64_C(100), speedup_x100 % UINT64_C(100),
           sys_red_x100 / UINT64_C(100), sys_red_x100 % UINT64_C(100));
}

static void suite_3_honest_syscall_benchmark(void) {
    const uint32_t total_pkts = 12800u; /* 200 rounds x 64 packets */
    const uint32_t payloads[] = { 256u, 1200u };
    const uint64_t expected_acc = ((uint64_t)(total_pkts - 1u) * (uint64_t)total_pkts) / UINT64_C(2);

    zc_io_sock_t tx_fd = ZC_IO_SOCK_INVALID;
    zc_io_sock_t rx_fd = ZC_IO_SOCK_INVALID;
    struct sockaddr_in rx_addr;
    create_loopback_udp_pair(&tx_fd, &rx_fd, &rx_addr);

    /* Warmup 2048 packets (unbatched + batched) to reach steady CPU P-state */
    (void)run_bench_unbatched(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u);
    (void)run_bench_batched(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u);

    printf("[BENCH] Suite 3: Real Linux 127.0.0.1 loopback UDP (%u pkts = 200x64, 0 heap alloc)\n",
           total_pkts);

    for (size_t pi = 0u; pi < sizeof(payloads) / sizeof(payloads[0]); ++pi) {
        uint32_t plen = payloads[pi];
        printf("  -- Payload: %u bytes --\n", plen);

        BenchResult base = run_bench_unbatched(tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen);
        BenchResult b32  = run_bench_batched(tx_fd, rx_fd, &rx_addr, total_pkts, 32u, plen);
        BenchResult b64  = run_bench_batched(tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen);

        assert(base.checksum_acc == expected_acc);
        assert(b32.checksum_acc  == expected_acc);
        assert(b64.checksum_acc  == expected_acc);
        assert(base.tx_syscalls  == total_pkts);
        assert(base.rx_syscalls  == total_pkts);
#if ZC_IO_HAVE_MMSG
        assert(b32.tx_syscalls == zc_io_ceil_div_u64(total_pkts, 32u));
        assert(b64.tx_syscalls == zc_io_ceil_div_u64(total_pkts, 64u));
#else
        assert(b32.tx_syscalls == total_pkts);
        assert(b64.tx_syscalls == total_pkts);
#endif

        print_bench_row("1-by-1 sendto+recvfrom",   &base, &base);
        print_bench_row("Batched B=32 sendmmsg+rx", &b32,  &base);
        print_bench_row("Batched B=64 sendmmsg+rx", &b64,  &base);
    }

    (void)close(tx_fd);
    (void)close(rx_fd);
    printf("[PASS] Suite 3: Benchmark completed with exact packet/checksum accounting\n");
}

int main(void) {
    suite_1_state_machine_and_guards();
    suite_2_loopback_udp_correctness();
    suite_2b_interleaved_single_ring_tx_rx();
    suite_3_honest_syscall_benchmark();
    printf("ALL C11 SYSCALL BATCH SUITES PASSED\n");
    return 0;
}
