// zc_sched_cpp: Priority round-robin PCB process scheduler (freestanding C++).
#include <stdint.h>

static const int ZC_SCHED_MAX_TASKS = 32;
static const int ZC_TASK_FREE = 0;
static const int ZC_TASK_READY = 1;
static const int ZC_TASK_RUNNING = 2;
static const int ZC_TASK_DONE = 3;

static int zc_task_pid[32];
static int zc_task_state_arr[32];
static int zc_task_prio_arr[32];
static int zc_task_work[32];
static int zc_next_pid = 1;
static int zc_cur_slot = -1;
static uint64_t zc_total_ticks = 0ULL;

void sched_init(void) {
    int i;
    zc_next_pid = 1;
    zc_cur_slot = -1;
    zc_total_ticks = 0ULL;
    for (i = 0; i < ZC_SCHED_MAX_TASKS; ++i) {
        zc_task_pid[i] = 0;
        zc_task_state_arr[i] = ZC_TASK_FREE;
        zc_task_prio_arr[i] = 0;
        zc_task_work[i] = 0;
    }
}

int sched_spawn(int prio, int work_units) {
    int i;
    int pid;
    if (work_units <= 0) {
        work_units = 1;
    }
    for (i = 0; i < ZC_SCHED_MAX_TASKS; ++i) {
        if (zc_task_state_arr[i] == ZC_TASK_FREE || zc_task_state_arr[i] == ZC_TASK_DONE) {
            pid = zc_next_pid;
            zc_next_pid = zc_next_pid + 1;
            zc_task_pid[i] = pid;
            zc_task_state_arr[i] = ZC_TASK_READY;
            zc_task_prio_arr[i] = prio;
            zc_task_work[i] = work_units;
            return pid;
        }
    }
    return -1;
}

int sched_tick(void) {
    int i;
    int best = -1;
    int best_prio = -1000000;
    int start = (zc_cur_slot >= 0) ? (zc_cur_slot + 1) : 0;

    zc_total_ticks = zc_total_ticks + 1ULL;
    if (zc_cur_slot >= 0 && zc_task_state_arr[zc_cur_slot] == ZC_TASK_RUNNING) {
        zc_task_state_arr[zc_cur_slot] = ZC_TASK_READY;
    }

    for (i = 0; i < ZC_SCHED_MAX_TASKS; ++i) {
        int idx = (start + i) % ZC_SCHED_MAX_TASKS;
        if (zc_task_state_arr[idx] == ZC_TASK_READY) {
            if (zc_task_prio_arr[idx] > best_prio) {
                best_prio = zc_task_prio_arr[idx];
                best = idx;
            }
        }
    }

    if (best < 0) {
        zc_cur_slot = -1;
        return 0;
    }

    zc_cur_slot = best;
    zc_task_state_arr[best] = ZC_TASK_RUNNING;
    zc_task_work[best] = zc_task_work[best] - 1;
    if (zc_task_work[best] <= 0) {
        zc_task_state_arr[best] = ZC_TASK_DONE;
    }
    return zc_task_pid[best];
}

int sched_kill(int pid) {
    int i;
    for (i = 0; i < ZC_SCHED_MAX_TASKS; ++i) {
        if (zc_task_pid[i] == pid && zc_task_state_arr[i] != ZC_TASK_FREE) {
            zc_task_state_arr[i] = ZC_TASK_DONE;
            zc_task_work[i] = 0;
            if (zc_cur_slot == i) {
                zc_cur_slot = -1;
            }
            return 0;
        }
    }
    return -1;
}

int sched_task_count(void) {
    int i;
    int cnt = 0;
    for (i = 0; i < ZC_SCHED_MAX_TASKS; ++i) {
        if (zc_task_state_arr[i] == ZC_TASK_READY || zc_task_state_arr[i] == ZC_TASK_RUNNING) {
            cnt = cnt + 1;
        }
    }
    return cnt;
}

int sched_running_pid(void) {
    if (zc_cur_slot < 0) {
        return 0;
    }
    return zc_task_pid[zc_cur_slot];
}

uint64_t sched_total_ticks(void) {
    return zc_total_ticks;
}

int sched_task_state(int idx) {
    if (idx < 0 || idx >= ZC_SCHED_MAX_TASKS) {
        return 0;
    }
    return zc_task_state_arr[idx];
}

int sched_task_prio(int idx) {
    if (idx < 0 || idx >= ZC_SCHED_MAX_TASKS) {
        return 0;
    }
    return zc_task_prio_arr[idx];
}

int sched_selftest(void) {
    int p1;
    int p2;
    sched_init();
    p1 = sched_spawn(1, 3);
    p2 = sched_spawn(10, 2);
    if (p1 <= 0 || p2 <= 0) {
        return 0;
    }
    if (sched_tick() != p2) {
        return 0;
    }
    if (sched_tick() != p2) {
        return 0;
    }
    if (sched_tick() != p1) {
        return 0;
    }
    return 1;
}
