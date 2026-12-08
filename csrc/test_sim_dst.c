/*
 * test_sim_dst.c — Comprehensive Verification & Stress Suite for:
 *   - csrc/zcvid_sim_dst.h (Wall 3 TigerBeetle-Grade Deterministic Simulation Engine)
 *   - csrc/zcrudp_multipath_fec.h (Ported ZCRUDP Problem #3)
 *   - csrc/zcrudp_mixed_scheduler.h (Ported ZCRUDP Problem #4)
 *
 * Strictly portable ISO C11 (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG)
 * and UBSan+ASan clean. Zero POSIX-only headers; zero floating-point in DST engine.
 */

#include "zcrudp_mixed_scheduler.h"
#include "zcrudp_multipath_fec.h"
#include "zcvid_sim_dst.h"

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

/* Static world instances: ZERO malloc, ZERO stack blowup */
static ZcSimWorld g_world_a;
static ZcSimWorld g_world_b;

/* =========================================================================
 * Strict-Aliasing-Safe Byte Serialization Helpers (memcpy only)
 * ========================================================================= */

static void write_u64_le(uint8_t *dst, uint64_t v) {
  for (uint32_t i = 0U; i < 8U; ++i) {
    dst[i] = (uint8_t)((v >> (i * 8U)) & 0xFFU);
  }
}

static uint64_t read_u64_le(const uint8_t *src) {
  uint64_t v = 0ULL;
  for (uint32_t i = 0U; i < 8U; ++i) {
    v |= ((uint64_t)src[i]) << (i * 8U);
  }
  return v;
}

static uint64_t parse_u64_str(const char *s) {
  uint64_t v = 0ULL;
  if (!s) {
    return 0ULL;
  }
  if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
    s += 2;
    while (*s) {
      uint64_t d = 0ULL;
      if (*s >= '0' && *s <= '9') {
        d = (uint64_t)(*s - '0');
      } else if (*s >= 'a' && *s <= 'f') {
        d = (uint64_t)(10 + (*s - 'a'));
      } else if (*s >= 'A' && *s <= 'F') {
        d = (uint64_t)(10 + (*s - 'A'));
      } else {
        break;
      }
      v = (v << 4U) | d;
      ++s;
    }
    return v;
  }
  while (*s >= '0' && *s <= '9') {
    v = v * 10ULL + (uint64_t)(*s - '0');
    ++s;
  }
  return v;
}

/* =========================================================================
 * Test 1: Lexicographic (deliver_ns, seq_id) Min-Heap & Virtual Clock
 * ========================================================================= */

static void test_min_heap_total_order_and_clock(void) {
  assert(zc_sim_world_init(&g_world_a, 0xCAFEBABE12345678ULL, 8U) == ZC_SIM_OK);

  /* Insert 2000 events with deliberate timestamp collisions & reversed delays */
  for (uint32_t i = 0U; i < 2000U; ++i) {
    uint64_t delay = (uint64_t)((2000U - i) % 137U) * 1000ULL;
    assert(zc_sim_schedule_timer(&g_world_a, (uint16_t)(i & 7U), delay, i, i * 3U) ==
           ZC_SIM_OK);
  }
  assert(zc_sim_pending_events(&g_world_a) == 2000U);

  uint64_t prev_ns = 0ULL;
  uint64_t prev_seq = 0ULL;
  bool have_prev = false;
  uint32_t popped = 0U;
  ZcSimEvent ev;
  while (zc_sim_step(&g_world_a, &ev) == ZC_SIM_OK) {
    if (have_prev) {
      assert(ev.deliver_ns > prev_ns ||
             (ev.deliver_ns == prev_ns && ev.seq_id > prev_seq));
    }
    assert(zc_sim_now_ns(&g_world_a) == ev.deliver_ns);
    prev_ns = ev.deliver_ns;
    prev_seq = ev.seq_id;
    have_prev = true;
    popped++;
  }
  assert(popped == 2000U);
  assert(zc_sim_pending_events(&g_world_a) == 0U);
  assert(zc_sim_step(&g_world_a, &ev) == ZC_SIM_ERR_EMPTY);

  /* Flight recorder retains newest 256 events cleanly */
  assert(zc_sim_flight_count(&g_world_a) == ZC_SIM_FLIGHT_CAP);
  ZcSimFlightEntry fe_first, fe_last;
  assert(zc_sim_flight_get(&g_world_a, 0U, &fe_first));
  assert(zc_sim_flight_get(&g_world_a, ZC_SIM_FLIGHT_CAP - 1U, &fe_last));
  assert(fe_first.time_ns <= fe_last.time_ns);
  assert(!zc_sim_flight_get(&g_world_a, ZC_SIM_FLIGHT_CAP, &fe_last));
}

/* =========================================================================
 * Test 2: 10,000 Simulated Hours in < 1 Second (Instant Idle-Time Jump)
 * ========================================================================= */

static uint64_t run_10000_hours_sim(ZcSimWorld *w, uint64_t seed,
                                    uint64_t *out_events) {
  const uint64_t target_ns = 10000ULL * 3600ULL * 1000000000ULL; /* 3.6e16 ns */
  const uint64_t heartbeat_period_ns = 3600ULL * 1000000000ULL;  /* 1 simulated hour */

  assert(zc_sim_world_init(w, seed, 8U) == ZC_SIM_OK);
  w->net_cfg.base_latency_ns = 2000000ULL; /* 2ms */
  w->net_cfg.jitter_max_ns = 1000000ULL;   /* 1ms */
  w->net_cfg.drop_ppm = 100000U;           /* 10% drop */
  w->net_cfg.dup_ppm = 50000U;             /* 5% dup */
  w->net_cfg.reorder_ppm = 100000U;        /* 10% reorder */
  w->net_cfg.pareto_scale_ns = 500000ULL;

  /* Schedule initial hourly timer on node 0 */
  assert(zc_sim_schedule_timer(w, 0U, heartbeat_period_ns, 1U, 0U) == ZC_SIM_OK);

  uint64_t prev_now = 0ULL;
  uint64_t rounds = 0ULL;
  ZcSimEvent ev;
  while (zc_sim_step(w, &ev) == ZC_SIM_OK) {
    assert(w->now_ns >= prev_now);
    prev_now = w->now_ns;

    if (ev.kind == ZC_SIM_EV_TIMER && ev.tag == 1U) {
      rounds++;
      uint8_t msg[16];
      write_u64_le(msg, rounds);
      write_u64_le(msg + 8, w->now_ns);
      uint16_t dst = (uint16_t)(1U + (rounds % 7ULL));
      int sent = zc_sim_net_send(w, 0U, dst, (uint32_t)rounds, msg, 16U);
      assert(sent >= 0);

      if (w->now_ns < target_ns) {
        assert(zc_sim_schedule_timer(w, 0U, heartbeat_period_ns, 1U,
                                     (uint32_t)rounds) == ZC_SIM_OK);
      }
    }
  }

  assert(w->now_ns >= target_ns);
  assert(rounds == 10000ULL);
  if (out_events) {
    *out_events = w->stats.events_dispatched;
  }
  return zc_sim_trace_digest(w);
}

static void test_10000_simulated_hours_under_1s(void) {
  clock_t t0 = clock();
  uint64_t ev_a = 0ULL;
  uint64_t ev_b = 0ULL;
  uint64_t dig_a = run_10000_hours_sim(&g_world_a, 0x10000ULL, &ev_a);
  clock_t t1 = clock();

  uint64_t dig_b = run_10000_hours_sim(&g_world_b, 0x10000ULL, &ev_b);
  assert(dig_a == dig_b);
  assert(ev_a == ev_b);
  assert(ev_a > 18000ULL);

  /* Wall-clock elapsed time in milliseconds (integer arithmetic) */
  uint64_t elapsed_ms =
      ((uint64_t)(t1 - t0) * 1000ULL) / (uint64_t)CLOCKS_PER_SEC;
  printf("[DST] 10,000 simulated hours (%llu events) completed in %llu ms, "
         "FNV-1a=0x%016llx\n",
         (unsigned long long)ev_a, (unsigned long long)elapsed_ms,
         (unsigned long long)dig_a);
  assert(elapsed_ms < 1000ULL);
}

/* =========================================================================
 * Test 3: Split-Stream PRNG Isolation & Asymmetric Network Fault Injection
 * ========================================================================= */

static void test_split_stream_rng_and_asymmetric_network(void) {
  assert(zc_sim_world_init(&g_world_a, 0x5555AAAA77771111ULL, 6U) == ZC_SIM_OK);
  assert(zc_sim_world_init(&g_world_b, 0x5555AAAA77771111ULL, 6U) == ZC_SIM_OK);

  /* Burn 1000 draws from app_rng and buggify_rng ONLY in world A */
  for (uint32_t i = 0U; i < 1000U; ++i) {
    (void)zc_sim_rng_u64(&g_world_a.app_rng);
    (void)zc_sim_rng_u64(&g_world_a.buggify_rng);
  }
  /* Verify net_rng, disk_rng, swarm_rng are 100% unperturbed! */
  for (uint32_t i = 0U; i < 64U; ++i) {
    assert(zc_sim_rng_u64(&g_world_a.net_rng) == zc_sim_rng_u64(&g_world_b.net_rng));
    assert(zc_sim_rng_u64(&g_world_a.disk_rng) == zc_sim_rng_u64(&g_world_b.disk_rng));
    assert(zc_sim_rng_u64(&g_world_a.swarm_rng) == zc_sim_rng_u64(&g_world_b.swarm_rng));
  }

  /* Asymmetric partition: 0 -> 1 blocked, 1 -> 0 allowed */
  assert(zc_sim_net_partition_dir(&g_world_a, 0U, 1U, true) == ZC_SIM_OK);
  assert(zc_sim_net_is_blocked(&g_world_a, 0U, 1U));
  assert(!zc_sim_net_is_blocked(&g_world_a, 1U, 0U));

  uint8_t pkt[32];
  memset(pkt, 0xA5, sizeof(pkt));
  assert(zc_sim_net_send(&g_world_a, 0U, 1U, 10U, pkt, 32U) == 0);
  assert(g_world_a.stats.pkts_dropped_partition == 1ULL);
  assert(zc_sim_net_send(&g_world_a, 1U, 0U, 11U, pkt, 32U) == 1);

  /* Heal and enable drop + dup + corrupt + reorder + bandwidth pacing */
  zc_sim_net_heal_all(&g_world_a);
  g_world_a.net_cfg.base_latency_ns = 1000000ULL;
  g_world_a.net_cfg.jitter_max_ns = 500000ULL;
  g_world_a.net_cfg.drop_ppm = 200000U;    /* 20% */
  g_world_a.net_cfg.dup_ppm = 150000U;     /* 15% */
  g_world_a.net_cfg.corrupt_ppm = 100000U; /* 10% */
  g_world_a.net_cfg.reorder_ppm = 200000U; /* 20% */
  g_world_a.net_cfg.pareto_scale_ns = 1000000ULL;
  g_world_a.net_cfg.link_rate_bps = 10000000ULL; /* 10 MB/s */

  uint32_t corrupted_seen = 0U;
  uint32_t dup_seen = 0U;
  uint32_t reorder_seen = 0U;
  for (uint32_t i = 0U; i < 600U; ++i) {
    (void)zc_sim_net_send(&g_world_a, 0U, 1U, i, pkt, 32U);
    if (zc_sim_pending_events(&g_world_a) > 100U) {
      ZcSimEvent ev;
      for (uint32_t k = 0U; k < 50U && zc_sim_step(&g_world_a, &ev) == ZC_SIM_OK; ++k) {
        if (ev.flags & ZC_SIM_FLAG_CORRUPTED) {
          corrupted_seen++;
        }
        if (ev.flags & ZC_SIM_FLAG_DUPLICATE) {
          dup_seen++;
        }
        if (ev.flags & ZC_SIM_FLAG_REORDERED) {
          reorder_seen++;
        }
      }
    }
  }
  ZcSimEvent ev;
  while (zc_sim_step(&g_world_a, &ev) == ZC_SIM_OK) {
    if (ev.flags & ZC_SIM_FLAG_CORRUPTED) {
      corrupted_seen++;
    }
    if (ev.flags & ZC_SIM_FLAG_DUPLICATE) {
      dup_seen++;
    }
    if (ev.flags & ZC_SIM_FLAG_REORDERED) {
      reorder_seen++;
    }
  }

  assert(g_world_a.stats.pkts_dropped_fault > 50ULL);
  assert(dup_seen > 20U);
  assert(corrupted_seen > 10U);
  assert(reorder_seen > 30U);
}

/* =========================================================================
 * Test 4: Sector-Epoch Virtual Disk & Torn-Write Crash Durability
 * ========================================================================= */

static void test_disk_torn_write_and_fsync_durability(void) {
  assert(zc_sim_world_init(&g_world_a, 0xD15C00004096ULL, 4U) == ZC_SIM_OK);

  /* Configure Node 0 with 512B sectors and Node 1 with 4096B (ARM64/NVMe) sectors */
  assert(zc_sim_disk_configure(&g_world_a, 0U, 512U, 16U) == ZC_SIM_OK);
  assert(zc_sim_disk_configure(&g_world_a, 1U, 4096U, 16U) == ZC_SIM_OK);

  g_world_a.disk_cfg.tear_ppm = 600000U;       /* 60% torn writes */
  g_world_a.disk_cfg.drop_dirty_ppm = 300000U; /* 30% dropped dirty */
  g_world_a.disk_cfg.bitrot_ppm = 0U;
  g_world_a.disk_cfg.misdirect_ppm = 0U;

  uint8_t sec_a[4096];
  uint8_t sec_b[4096];
  uint8_t rd[4096];
  memset(sec_a, 0x11, sizeof(sec_a));
  memset(sec_b, 0xEE, sizeof(sec_b));

  /* Write sector 0 and sector 1 on 4096B disk, then fsync */
  assert(zc_sim_disk_write(&g_world_a, 1U, 0U, sec_a, 4096U) == ZC_SIM_OK);
  assert(zc_sim_disk_write(&g_world_a, 1U, 1U, sec_a, 4096U) == ZC_SIM_OK);
  assert(zc_sim_disk_fsync(&g_world_a, 1U) == ZC_SIM_OK);

  uint32_t tears_observed = 0U;
  uint32_t drops_observed = 0U;
  uint32_t full_commits_observed = 0U;

  /* Over 100 crash cycles: dirty-write ONLY sector 1 (never sector 0), crash without fsync */
  for (uint32_t iter = 0U; iter < 100U; ++iter) {
    /* Reset sector 1 durably to sec_a before each crash experiment */
    assert(zc_sim_disk_write(&g_world_a, 1U, 1U, sec_a, 4096U) == ZC_SIM_OK);
    assert(zc_sim_disk_fsync(&g_world_a, 1U) == ZC_SIM_OK);

    /* Un-fsynced dirty write of sec_b to sector 1 */
    assert(zc_sim_disk_write(&g_world_a, 1U, 1U, sec_b, 4096U) == ZC_SIM_OK);

    /* Crash & recover */
    assert(zc_sim_node_crash(&g_world_a, 1U) == ZC_SIM_OK);
    assert(zc_sim_disk_read(&g_world_a, 1U, 0U, rd, 4096U) == ZC_SIM_ERR_CRASHED);
    assert(zc_sim_node_recover(&g_world_a, 1U) == ZC_SIM_OK);

    /* INVARIANT (ZcvidSimDst.crash_preserves_clean_sectors): sector 0 is 100% intact! */
    assert(zc_sim_disk_read(&g_world_a, 1U, 0U, rd, 4096U) == ZC_SIM_OK);
    assert(memcmp(rd, sec_a, 4096U) == 0);

    /* Inspect sector 1: must be dropped (all 0x11), whole (all 0xEE), or torn prefix */
    assert(zc_sim_disk_read(&g_world_a, 1U, 1U, rd, 4096U) == ZC_SIM_OK);
    if (memcmp(rd, sec_a, 4096U) == 0) {
      drops_observed++;
    } else if (memcmp(rd, sec_b, 4096U) == 0) {
      full_commits_observed++;
    } else {
      /* Verify exact torn-write structure: prefix of 0xEE followed by suffix of 0x11 */
      uint32_t k = 0U;
      while (k < 4096U && rd[k] == 0xEEU) {
        k++;
      }
      assert(k >= 1U && k < 4096U);
      for (uint32_t j = k; j < 4096U; ++j) {
        assert(rd[j] == 0x11U);
      }
      tears_observed++;
    }
  }

  assert(tears_observed > 20U);
  assert(drops_observed > 5U);
  assert(full_commits_observed >= 1U);
  assert(g_world_a.stats.disk_tears == (uint64_t)tears_observed);

  /* Silent bitrot test */
  g_world_a.disk_cfg.bitrot_ppm = ZC_SIM_PPM_SCALE; /* 100% */
  assert(zc_sim_disk_read(&g_world_a, 1U, 0U, rd, 4096U) == ZC_SIM_OK);
  assert(memcmp(rd, sec_a, 4096U) != 0);
  assert(g_world_a.stats.disk_bitrots == 1ULL);
}

/* =========================================================================
 * Test 5: 3-Node WAL + ARQ Cluster — 1-Seed Bug Discovery & Exact Replay
 * ========================================================================= */

typedef struct {
  bool violation_found;
  uint32_t violation_step;
  uint32_t violation_record_id;
  uint64_t trace_digest;
  uint32_t commits_acked;
  uint32_t crashes_survived;
} WalDstResult;

static uint64_t wal_checksum(uint64_t rec_id, uint64_t val) {
  uint64_t h = ZC_SIM_FNV1A_OFFSET;
  h = zc_sim_fnv1a_u64(h, rec_id);
  h = zc_sim_fnv1a_u64(h, val);
  return h;
}

static void encode_wal_sector(uint8_t sec[512], uint64_t rec_id, uint64_t val) {
  memset(sec, 0, 512U);
  write_u64_le(sec + 0, 0x57414C315A433130ULL); /* "WAL1ZC10" */
  write_u64_le(sec + 8, rec_id);
  write_u64_le(sec + 16, val);
  /* Write trailing checksum at end of 512B sector so torn writes always break it! */
  write_u64_le(sec + 504, wal_checksum(rec_id, val));
}

static bool decode_wal_sector(const uint8_t sec[512], uint64_t *out_rec_id,
                              uint64_t *out_val) {
  if (read_u64_le(sec + 0) != 0x57414C315A433130ULL) {
    return false;
  }
  uint64_t rid = read_u64_le(sec + 8);
  uint64_t val = read_u64_le(sec + 16);
  uint64_t cks = read_u64_le(sec + 504);
  if (cks != wal_checksum(rid, val)) {
    return false;
  }
  *out_rec_id = rid;
  *out_val = val;
  return true;
}

/* Runs a 3-node WAL replication simulation under Swarm Testing.
 * When `plant_unfsynced_bug == true`, follower node 1 occasionally skips `fsync`
 * before ACKing a write (triggered by `zc_sim_buggify`), which causes a durable
 * commit loss or torn sector across crashes! */
static WalDstResult run_wal_cluster_seed(ZcSimWorld *w, uint64_t seed,
                                         bool plant_unfsynced_bug) {
  WalDstResult res;
  memset(&res, 0, sizeof(res));

  assert(zc_sim_world_init_swarm(w, seed, 3U) == ZC_SIM_OK);
  /* Disable silent bitrot for durability invariant (bitrot is orthogonal to fsync) */
  w->disk_cfg.bitrot_ppm = 0U;
  /* Ensure tear/drop faults are active when testing crash durability */
  if (w->disk_cfg.tear_ppm < 250000U) {
    w->disk_cfg.tear_ppm = 350000U;
  }
  if (w->disk_cfg.drop_dirty_ppm < 200000U) {
    w->disk_cfg.drop_dirty_ppm = 350000U;
  }
  for (uint16_t n = 0U; n < 3U; ++n) {
    assert(zc_sim_disk_configure(w, n, 512U, 32U) == ZC_SIM_OK);
  }

  /* Committed oracle log: records that received quorum ACK */
  uint64_t oracle_val[32];
  bool oracle_committed[32];
  memset(oracle_val, 0, sizeof(oracle_val));
  memset(oracle_committed, 0, sizeof(oracle_committed));

  uint32_t next_rec = 1U;
  assert(zc_sim_schedule_timer(w, 0U, 1000000ULL, 100U, 0U) == ZC_SIM_OK); /* client write */
  assert(zc_sim_schedule_timer(w, 1U, 7000000ULL, 200U, 0U) == ZC_SIM_OK); /* crash chaos */

  uint32_t steps = 0U;
  ZcSimEvent ev;
  while (steps < 400U && zc_sim_step(w, &ev) == ZC_SIM_OK) {
    steps++;

    if (ev.kind == ZC_SIM_EV_TIMER && ev.tag == 100U && next_rec < 28U) {
      /* Leader (node 0) proposes record `rec_id` to follower (node 1) */
      uint32_t rid = next_rec++;
      uint64_t val = (uint64_t)rid * 0x9E3779B9ULL ^ seed;
      uint8_t pkt[24];
      write_u64_le(pkt + 0, (uint64_t)rid);
      write_u64_le(pkt + 8, val);
      write_u64_le(pkt + 16, wal_checksum((uint64_t)rid, val));

      /* Leader persists durably on node 0 */
      if (!zc_sim_node_is_crashed(w, 0U)) {
        uint8_t sec[512];
        encode_wal_sector(sec, (uint64_t)rid, val);
        assert(zc_sim_disk_write(w, 0U, rid, sec, 512U) == ZC_SIM_OK);
        assert(zc_sim_disk_fsync(w, 0U) == ZC_SIM_OK);
        (void)zc_sim_net_send(w, 0U, 1U, 1U, pkt, 24U);
      }

      /* Toggle transient asymmetric partition occasionally */
      if ((w->swarm.feature_mask & ZC_SIM_SWARM_PARTITION) &&
          zc_sim_rng_chance_ppm(&w->app_rng, 100000U)) {
        bool blk = !zc_sim_net_is_blocked(w, 0U, 1U);
        (void)zc_sim_net_partition_dir(w, 0U, 1U, blk);
      }

      if (next_rec < 28U) {
        (void)zc_sim_schedule_timer(w, 0U, 2000000ULL, 100U, rid);
      }
    } else if (ev.kind == ZC_SIM_EV_NET_PKT && ev.tag == 1U && ev.dst == 1U) {
      /* Follower (node 1) receives replication packet */
      if (zc_sim_node_is_crashed(w, 1U) || ev.payload_len != 24U) {
        continue;
      }
      uint64_t rid = read_u64_le(ev.payload + 0);
      uint64_t val = read_u64_le(ev.payload + 8);
      uint64_t cks = read_u64_le(ev.payload + 16);
      /* Wire integrity check rejects bit-flip corrupted packets */
      if (cks != wal_checksum(rid, val) || rid == 0ULL || rid >= 32ULL) {
        continue;
      }

      uint8_t sec[512];
      encode_wal_sector(sec, rid, val);
      if (zc_sim_disk_write(w, 1U, (uint32_t)rid, sec, 512U) == ZC_SIM_OK) {
        bool skip_fsync =
            plant_unfsynced_bug && zc_sim_buggify(w, 7U, 350000U);
        if (!skip_fsync) {
          assert(zc_sim_disk_fsync(w, 1U) == ZC_SIM_OK);
        }
        /* Follower ACKs commit to leader -> oracle records committed! */
        oracle_committed[rid] = true;
        oracle_val[rid] = val;
        res.commits_acked++;
      }
    } else if (ev.kind == ZC_SIM_EV_TIMER && ev.tag == 200U) {
      /* Crash follower node 1, recover immediately, and verify EVERY ACKed record! */
      assert(zc_sim_node_crash(w, 1U) == ZC_SIM_OK);
      assert(zc_sim_node_recover(w, 1U) == ZC_SIM_OK);
      res.crashes_survived++;

      for (uint32_t r = 1U; r < 32U; ++r) {
        if (!oracle_committed[r]) {
          continue;
        }
        uint8_t rd[512];
        assert(zc_sim_disk_read(w, 1U, r, rd, 512U) == ZC_SIM_OK);
        uint64_t got_rid = 0ULL;
        uint64_t got_val = 0ULL;
        if (!decode_wal_sector(rd, &got_rid, &got_val) ||
            got_rid != (uint64_t)r || got_val != oracle_val[r]) {
          res.violation_found = true;
          res.violation_step = steps;
          res.violation_record_id = r;
          res.trace_digest = zc_sim_trace_digest(w);
          return res;
        }
      }

      if (next_rec < 28U) {
        (void)zc_sim_schedule_timer(w, 1U, 6000000ULL, 200U, steps);
      }
    }
  }

  res.trace_digest = zc_sim_trace_digest(w);
  return res;
}

static void test_one_seed_bug_discovery_and_exact_replay(void) {
  /* Phase A: Discover planted un-fsynced commit bug automatically via Swarm DST */
  uint64_t failing_seed = 0ULL;
  WalDstResult bug_run;
  memset(&bug_run, 0, sizeof(bug_run));

  for (uint64_t s = 1ULL; s <= 200ULL; ++s) {
    WalDstResult r = run_wal_cluster_seed(&g_world_a, s, true);
    if (r.violation_found) {
      failing_seed = s;
      bug_run = r;
      break;
    }
  }
  assert(failing_seed != 0ULL);
  assert(bug_run.violation_found);

  /* Phase B: 1-Seed Exact Replay — must reproduce IDENTICAL step, record, digest & flight */
  WalDstResult replay = run_wal_cluster_seed(&g_world_b, failing_seed, true);
  assert(replay.violation_found == bug_run.violation_found);
  assert(replay.violation_step == bug_run.violation_step);
  assert(replay.violation_record_id == bug_run.violation_record_id);
  assert(replay.trace_digest == bug_run.trace_digest);
  assert(zc_sim_flight_count(&g_world_a) == zc_sim_flight_count(&g_world_b));
  uint32_t fcnt = zc_sim_flight_count(&g_world_a);
  for (uint32_t i = 0U; i < fcnt; ++i) {
    ZcSimFlightEntry ea, eb;
    assert(zc_sim_flight_get(&g_world_a, i, &ea));
    assert(zc_sim_flight_get(&g_world_b, i, &eb));
    assert(ea.time_ns == eb.time_ns && ea.seq_id == eb.seq_id &&
           ea.op == eb.op && ea.aux0 == eb.aux0 && ea.aux1 == eb.aux1);
  }

  printf("[DST] Planted un-fsynced WAL bug caught on seed=%llu (step=%u, rec=%u), "
         "1-seed replay bit-exact FNV-1a=0x%016llx\n",
         (unsigned long long)failing_seed, bug_run.violation_step,
         bug_run.violation_record_id, (unsigned long long)bug_run.trace_digest);

  /* Phase C: Fixed WAL (fsync before ACK) survives 100 Swarm seeds with 0 violations! */
  uint64_t total_commits = 0ULL;
  uint64_t total_crashes = 0ULL;
  for (uint64_t s = 1ULL; s <= 100ULL; ++s) {
    WalDstResult r1 = run_wal_cluster_seed(&g_world_a, s, false);
    assert(!r1.violation_found);
    total_commits += r1.commits_acked;
    total_crashes += r1.crashes_survived;
    if (s == 1ULL || s == 42ULL || s == 100ULL) {
      WalDstResult r2 = run_wal_cluster_seed(&g_world_b, s, false);
      assert(r1.trace_digest == r2.trace_digest);
    }
  }
  assert(total_commits > 200ULL);
  assert(total_crashes > 200ULL);
  printf("[DST] Fixed WAL survived 100 Swarm seeds (%llu commits, %llu crashes, 0 violations)\n",
         (unsigned long long)total_commits, (unsigned long long)total_crashes);
}

/* =========================================================================
 * Test 6: DST Stress-Testing of Ported ZCRUDP #3 (zcrudp_multipath_fec.h)
 *         and ZCRUDP #4 (zcrudp_mixed_scheduler.h)
 * ========================================================================= */

static void test_zcrudp_multipath_fec_under_dst(void) {
  assert(zc_sim_world_init(&g_world_a, 0xFECFEC0000000003ULL, 4U) == ZC_SIM_OK);

  /* Node 0 = sender, Node 1 = receiver over 2 asymmetric paths modeled via DST */
  zcrudp_mp_path_param_s p1 = {2000U, 40000000U, (1U << 26), (1U << 28), 32U, 0U}; /* 2ms, 6.25% / 25% */
  zcrudp_mp_path_param_s p2 = {9000U, 40000000U, (1U << 26), (1U << 28), 32U, 0U}; /* 9ms, 6.25% / 25% */

  const uint16_t k_src = 12U;
  const uint16_t max_r = 6U;
  const uint32_t shock_q30 = (1U << 27); /* 12.5% common shock */
  zcrudp_mp_split_plan_s plan;
  assert(zcrudp_mp_optimize_split(k_src, 1000U, 20000ULL, &p1, &p2,
                                  shock_q30, max_r, 0U, &plan) == 0);
  assert(plan.feasible == 1U);
  assert(plan.k1 + plan.k2 == k_src);
  assert((uint32_t)plan.k1 + plan.r1 + plan.k2 + plan.r2 < (uint32_t)(2U * k_src));
  assert(plan.k1 + plan.r1 <= plan.n1_max);
  assert(plan.k2 + plan.r2 <= plan.n2_max);
  /* Systematic symbols prioritize lower-delay Path 1 */
  uint16_t n1 = (uint16_t)(plan.k1 + plan.r1);
  uint16_t n2 = (uint16_t)(plan.k2 + plan.r2);
  assert(plan.k1 == ((k_src < n1) ? k_src : n1));

  /* Verify arrival monotonicity across DST sweep */
  uint32_t m_base = zcrudp_mp_eval_miss_q30(k_src, n1, n2, &p1, &p2, shock_q30);
  uint32_t m_plus1 = zcrudp_mp_eval_miss_q30(k_src, (uint16_t)(n1 + 1U), n2, &p1, &p2, shock_q30);
  uint32_t m_plus2 = zcrudp_mp_eval_miss_q30(k_src, n1, (uint16_t)(n2 + 1U), &p1, &p2, shock_q30);
  assert(m_plus1 <= m_base);
  assert(m_plus2 <= m_base);

  /* Run 200 simulated blocks through ZcSimWorld comparing Joint Cauchy (K+R < 2K)
   * vs 2x Duplication (2K packets) under common-shock correlated losses! */
  uint32_t cauchy_recovered = 0U;
  uint32_t dup2x_recovered = 0U;
  for (uint32_t blk = 0U; blk < 200U; ++blk) {
    bool common_shock = zc_sim_rng_chance_ppm(&g_world_a.app_rng, 125000U);
    uint32_t loss_ppm = common_shock ? 250000U : 62500U;

    /* Simulate Joint Cauchy block over Path 1 (2ms) and Path 2 (9ms) */
    g_world_a.net_cfg.drop_ppm = loss_ppm;
    g_world_a.net_cfg.dup_ppm = 0U;
    g_world_a.net_cfg.corrupt_ppm = 0U;
    g_world_a.net_cfg.reorder_ppm = 100000U;
    g_world_a.net_cfg.pareto_scale_ns = 200000ULL;

    uint8_t dummy[8];
    write_u64_le(dummy, (uint64_t)blk);

    g_world_a.net_cfg.base_latency_ns = 2000000ULL;
    for (uint16_t i = 0U; i < n1; ++i) {
      (void)zc_sim_net_send(&g_world_a, 0U, 1U, blk, dummy, 8U);
    }
    g_world_a.net_cfg.base_latency_ns = 9000000ULL;
    for (uint16_t i = 0U; i < n2; ++i) {
      (void)zc_sim_net_send(&g_world_a, 2U, 1U, blk, dummy, 8U);
    }

    uint16_t arrived = 0U;
    ZcSimEvent ev;
    while (zc_sim_step(&g_world_a, &ev) == ZC_SIM_OK) {
      if (ev.kind == ZC_SIM_EV_NET_PKT && ev.tag == blk) {
        arrived++;
      }
    }
    if (arrived >= k_src) {
      cauchy_recovered++;
    }

    /* Compare against 2x Duplication (sending all K=12 on both paths = 24 pkts) */
    bool dup_ok = true;
    for (uint16_t sym = 0U; sym < k_src; ++sym) {
      bool lost1 = zc_sim_rng_chance_ppm(&g_world_a.app_rng, loss_ppm);
      bool lost2 = zc_sim_rng_chance_ppm(&g_world_a.app_rng, loss_ppm);
      if (lost1 && lost2) {
        dup_ok = false;
      }
    }
    if (dup_ok) {
      dup2x_recovered++;
    }
  }

  printf("[DST] ZCRUDP #3 Multipath Cauchy FEC (<2x pkts: %u vs 24): "
         "recovered %u/200 vs 2x-dup %u/200\n",
         (unsigned)(n1 + n2), cauchy_recovered, dup2x_recovered);
  assert(cauchy_recovered >= dup2x_recovered);
}

static void test_zcrudp_mixed_scheduler_under_dst(void) {
  assert(zc_sim_world_init(&g_world_a, 0x5C4ED00000000004ULL, 4U) == ZC_SIM_OK);

  zcrudp_sched_config_s cfg = {
      .link_rate_bps = 37500000U,  /* 300 Mbit/s */
      .video_rate_bps = 37500000U, /* 300 Mbit/s */
      .wakeup_theta_us = 250U,
      .crit_burst_bytes = 512U,
      .crit_rate_bps = 100000U,
      .max_low_pkt_bytes = 1400U,
      .crit_reserve_bytes = 1024U,
      .max_tokens_bytes = 32768U,
  };
  zcrudp_mixed_sched_s sched;
  assert(zcrudp_mixed_sched_init(&sched, &cfg, 0ULL) == 0);

  uint64_t wc_bound_us = zcrudp_mixed_sched_wc_delay_us(&cfg);
  assert(wc_bound_us >= 250ULL && wc_bound_us < 1000ULL);

  /* Drive scheduler from ZcSimWorld virtual clock over 500 simulated ticks (250 us each):
   * saturate with 300 Mbit/s video frames + telemetry while injecting Class-0 critical packets */
  uint32_t frame_id = 1U;
  uint32_t crit_sent = 0U;
  uint32_t video_sent = 0U;
  uint64_t max_obs_crit_delay_us = 0ULL;
  uint64_t crit_enq_us = 0ULL;
  bool crit_pending = false;

  assert(zc_sim_schedule_timer(&g_world_a, 0U, 250000ULL, 1U, 0U) == ZC_SIM_OK);

  ZcSimEvent ev;
  for (uint32_t tick = 1U; tick <= 500U && zc_sim_step(&g_world_a, &ev) == ZC_SIM_OK; ++tick) {
    uint64_t now_us = zc_sim_now_ns(&g_world_a) / 1000ULL;

    /* Submit heavy video frame every 10 ticks (2.5ms) with tight deadline */
    if (tick % 10U == 1U) {
      /* Intentionally submit some impossible deadlines to exercise optimal frame drop */
      uint64_t dl_us = (tick % 50U == 1U) ? (now_us + 50ULL) : (now_us + 8000ULL);
      assert(zcrudp_mixed_sched_submit_video_frame(&sched, frame_id++, 16U, 1200U, 2U,
                                                   dl_us, now_us) == 0);
    }
    /* Inject bursty loss on video occasionally */
    if (sched.video.active && zc_sim_rng_chance_ppm(&g_world_a.app_rng, 50000U)) {
      (void)zcrudp_mixed_sched_report_video_loss(&sched, 3U);
    }

    /* Enqueue Class-0 critical control packet every 4 ticks */
    if (!crit_pending && (tick % 4U == 0U)) {
      assert(zcrudp_mixed_sched_enqueue_crit(&sched, 256U) == 0);
      crit_enq_us = now_us;
      crit_pending = true;
    }
    /* Enqueue Class-1 telemetry packet every 3 ticks */
    if (tick % 3U == 0U) {
      (void)zcrudp_mixed_sched_enqueue_telem(&sched, 400U);
    }

    /* Dispatch packets available at `now_us` and verify formal invariants! */
    for (uint32_t burst = 0U; burst < 16U; ++burst) {
      uint8_t cls = 0U;
      uint16_t bytes = 0U;
      int rc = zcrudp_mixed_sched_dispatch_next(&sched, now_us, &cls, &bytes);
      if (rc != 0) {
        break;
      }
      if (cls == ZCRUDP_PRIO_CRITICAL) {
        crit_sent++;
        if (crit_pending) {
          uint64_t delay_us = now_us - crit_enq_us;
          if (delay_us > max_obs_crit_delay_us) {
            max_obs_crit_delay_us = delay_us;
          }
          assert(delay_us <= wc_bound_us);
          crit_pending = false;
        }
      } else {
        /* FORMAL INVARIANT (ZcrudpMixedScheduler.token_reserve_isolation):
         * After ANY Class 1/2 send, remaining tokens >= crit_reserve_bytes! */
        assert((sched.tokens_q16 >> 16U) >= (uint64_t)cfg.crit_reserve_bytes);
        if (cls == ZCRUDP_PRIO_VIDEO) {
          video_sent++;
        }
      }
    }

    if (tick < 500U) {
      assert(zc_sim_schedule_timer(&g_world_a, 0U, 250000ULL, 1U, tick) == ZC_SIM_OK);
    }
  }

  assert(crit_sent >= 100U);
  assert(video_sent > 0U);
  assert(sched.frames_dropped > 0U);
  assert(max_obs_crit_delay_us <= wc_bound_us);

  /* 32-bit serial wrap-around safety check (ZcrudpMixedScheduler.frameIdAfter_asym) */
  assert(zcrudp_mixed_sched_frame_id_after(0U, 0xFFFFFFFFU));
  assert(!zcrudp_mixed_sched_frame_id_after(0xFFFFFFFFU, 0U));
  assert(!zcrudp_mixed_sched_frame_id_after(42U, 42U));

  printf("[DST] ZCRUDP #4 Mixed Scheduler: crit_sent=%u (max_delay=%lluus <= bound=%lluus), "
         "video_sent=%u, optimal_drops=%u\n",
         crit_sent, (unsigned long long)max_obs_crit_delay_us,
         (unsigned long long)wc_bound_us, video_sent, sched.frames_dropped);
}

/* =========================================================================
 * Main Entrypoint (supports `--replay-seed <seed>` and `--swarm-seeds <N>`)
 * ========================================================================= */

int main(int argc, char **argv) {
  if (argc >= 3 && strcmp(argv[1], "--replay-seed") == 0) {
    uint64_t seed = parse_u64_str(argv[2]);
    bool plant_bug = (argc >= 4 && strcmp(argv[3], "--bug") == 0);
    WalDstResult r = run_wal_cluster_seed(&g_world_a, seed, plant_bug);
    printf("SEED=%llu BUG=%d VIOLATION=%d STEP=%u REC=%u COMMITS=%u CRASHES=%u DIGEST=0x%016llx\n",
           (unsigned long long)seed, plant_bug ? 1 : 0, r.violation_found ? 1 : 0,
           r.violation_step, r.violation_record_id, r.commits_acked,
           r.crashes_survived, (unsigned long long)r.trace_digest);
    return 0;
  }

  if (argc >= 3 && strcmp(argv[1], "--swarm-seeds") == 0) {
    uint64_t count = parse_u64_str(argv[2]);
    uint64_t combined_digest = ZC_SIM_FNV1A_OFFSET;
    uint64_t total_commits = 0ULL;
    uint64_t total_crashes = 0ULL;
    for (uint64_t s = 1ULL; s <= count; ++s) {
      WalDstResult r = run_wal_cluster_seed(&g_world_a, s, false);
      if (r.violation_found) {
        fprintf(stderr, "FAIL: unexpected violation on fixed WAL seed=%llu\n",
                (unsigned long long)s);
        return 1;
      }
      total_commits += r.commits_acked;
      total_crashes += r.crashes_survived;
      combined_digest = zc_sim_fnv1a_u64(combined_digest, r.trace_digest);
    }
    printf("SWARM_SEEDS=%llu VIOLATIONS=0 COMMITS=%llu CRASHES=%llu COMBINED_DIGEST=0x%016llx\n",
           (unsigned long long)count, (unsigned long long)total_commits,
           (unsigned long long)total_crashes, (unsigned long long)combined_digest);
    return 0;
  }

  test_min_heap_total_order_and_clock();
  test_10000_simulated_hours_under_1s();
  test_split_stream_rng_and_asymmetric_network();
  test_disk_torn_write_and_fsync_durability();
  test_one_seed_bug_discovery_and_exact_replay();
  test_zcrudp_multipath_fec_under_dst();
  test_zcrudp_mixed_scheduler_under_dst();

  printf("ALL Wall 3 DST & ZCRUDP #3/#4 C11 tests PASSED.\n");
  return 0;
}
