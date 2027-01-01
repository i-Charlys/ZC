//! The same work as ready.c, one Tokio task per task: ready VARIANT TASKS INTERVAL_NS EVENTS
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering::*};
use std::time::Instant;
use tokio::sync::Notify;

#[repr(align(64))]
struct State {
    count: AtomicU64,
    acc: AtomicU64,
}

struct Shared {
    busy: Vec<AtomicBool>,
    sent: Vec<AtomicU64>,
    state: Vec<State>,
    notify: Vec<Notify>,
    lat: Vec<AtomicU32>,
    nlat: AtomicU64,
    done: AtomicU64,
    ready: AtomicU64,
    base: Instant,
    events: u64,
}

impl Shared {
    fn now(&self) -> u64 {
        self.base.elapsed().as_nanos() as u64 + 1
    }
}

fn clock(id: libc::clockid_t) -> u64 {
    let mut t = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe { libc::clock_gettime(id, &mut t) };
    t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
}

fn pin(cpu: usize) {
    unsafe {
        let mut s: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_SET(cpu, &mut s);
        libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &s);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args[2].parse().unwrap();
    let interval: u64 = args[3].parse().unwrap();
    let events: u64 = args[4].parse().unwrap();

    let s = Arc::new(Shared {
        busy: (0..n).map(|_| AtomicBool::new(false)).collect(),
        sent: (0..n).map(|_| AtomicU64::new(0)).collect(),
        state: (0..n).map(|_| State { count: 0.into(), acc: 0.into() }).collect(),
        notify: (0..n).map(|_| Notify::new()).collect(),
        lat: (0..events / 64 + 2).map(|_| AtomicU32::new(0)).collect(),
        nlat: 0.into(),
        done: 0.into(),
        ready: 0.into(),
        base: Instant::now(),
        events,
    });
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(1).on_thread_start(|| pin(1)).build().unwrap();
    let (tx, rx) = std::sync::mpsc::channel::<()>();
    for i in 0..n {
        let s = s.clone();
        let tx = tx.clone();
        rt.spawn(async move {
            s.ready.fetch_add(1, Release);
            loop {
                s.notify[i].notified().await;
                // One owner per row: plain load and store, no read-modify-write.
                let t = &s.state[i];
                let count = t.count.load(Relaxed) + 1;
                t.count.store(count, Relaxed);
                t.acc.store((t.acc.load(Relaxed) ^ i as u64).wrapping_mul(0x100000001b3).wrapping_add(count), Relaxed);
                let sent = s.sent[i].load(Relaxed);
                if sent != 0 {
                    let k = s.nlat.fetch_add(1, Relaxed) as usize;
                    s.lat[k].store((s.now() - sent) as u32, Relaxed);
                }
                s.busy[i].store(false, Release);
                // A single worker thread, so this counter is never contended.
                let d = s.done.load(Relaxed) + 1;
                s.done.store(d, Release);
                if d == s.events {
                    tx.send(()).unwrap();
                }
            }
        });
    }
    while s.ready.load(Acquire) != n as u64 {}

    pin(0);
    let mut rng: u64 = 0x9E3779B97F4A7C15;
    let cpu = clock(libc::CLOCK_PROCESS_CPUTIME_ID);
    let own = clock(libc::CLOCK_THREAD_CPUTIME_ID);
    let start = s.now();
    let mut next = start;
    for m in 0..events {
        if interval != 0 {
            next += interval;
            while s.now() < next {}
        }
        let i = loop {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            let i = (((rng >> 32) * n as u64) >> 32) as usize;
            if !s.busy[i].load(Acquire) {
                break i;
            }
        };
        s.busy[i].store(true, Relaxed);
        s.sent[i].store(if m % 64 == 0 { s.now() } else { 0 }, Relaxed);
        s.notify[i].notify_one();
    }
    let own = clock(libc::CLOCK_THREAD_CPUTIME_ID) - own;
    rx.recv().unwrap();
    let wall = s.now() - start;
    let cpu = clock(libc::CLOCK_PROCESS_CPUTIME_ID) - cpu - own;

    let total: u64 = s.state.iter().map(|t| t.count.load(Relaxed)).sum();
    assert_eq!(total, events, "lost events");
    let mut lat: Vec<u32> = s.lat[..s.nlat.load(Relaxed) as usize].iter().map(|l| l.load(Relaxed)).collect();
    lat.sort_unstable();
    let mut u: libc::rusage = unsafe { std::mem::zeroed() };
    unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut u) };
    println!(
        "{:.1} {:.1} {} {} {}",
        wall as f64 / events as f64,
        cpu as f64 / events as f64,
        lat[lat.len() / 2],
        lat[lat.len() * 99 / 100],
        u.ru_maxrss
    );
}
