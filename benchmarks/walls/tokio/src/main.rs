//! The same work as walls.c with Tokio.
//!   walls classic : one task per source, which waits for its values
//!   walls delta   : one task receives everything and adds
use std::sync::Arc;
use std::sync::atomic::{AtomicI64, AtomicU32, AtomicU64, Ordering::*};
use std::time::Instant;
use tokio::sync::mpsc;

#[derive(Clone, Copy)]
struct Msg {
    src: u32,
    val: u32,
    t: u64,
}

struct Shared {
    totals: [AtomicI64; 64],
    lat: Vec<AtomicU32>,
    nlat: AtomicU64,
    base: Instant,
}

impl Shared {
    fn now(&self) -> u64 {
        self.base.elapsed().as_nanos() as u64 + 1
    }
    fn seen(&self, m: Msg) {
        if m.t != 0 {
            let k = self.nlat.fetch_add(1, Relaxed) as usize;
            self.lat[k].store((self.now() - m.t) as u32, Relaxed);
        }
    }
}

fn env(name: &str, fallback: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(fallback)
}

fn pin(cpu: usize) {
    unsafe {
        let mut s: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_SET(cpu, &mut s);
        libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &s);
    }
}

fn main() {
    let classic = std::env::args().nth(1).as_deref() == Some("classic");
    let (sources, each) = (env("W_SOURCES", 10000), env("W_EACH", 400));
    let interval = env("W_INTERVAL", 0) as u64;
    let total = sources * each;
    let mut order: Vec<u32> = (0..total as u32).collect();
    let mut rng: u64 = 0x9E3779B97F4A7C15;
    for i in (1..total).rev() {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        order.swap(i, (rng % (i as u64 + 1)) as usize);
    }
    let s = Arc::new(Shared {
        totals: std::array::from_fn(|_| AtomicI64::new(0)),
        lat: (0..total / 64 + 2).map(|_| AtomicU32::new(0)).collect(),
        nlat: 0.into(),
        base: Instant::now(),
    });
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(1).on_thread_start(|| pin(1)).build().unwrap();

    let mut per_source = Vec::new();
    let mut fan_in = None;
    let mut handles = Vec::new();
    if classic {
        for src in 0..sources {
            let (tx, mut rx) = mpsc::channel::<Msg>(4);
            per_source.push(tx);
            let s = s.clone();
            handles.push(rt.spawn(async move {
                let mut sum = 0i64;
                for _ in 0..each {
                    let m = rx.recv().await.unwrap();
                    sum += m.val as i64;
                    s.seen(m);
                }
                s.totals[src & 63].fetch_add(sum, Relaxed);
            }));
        }
    } else {
        let (tx, mut rx) = mpsc::channel::<Msg>(65536);
        fan_in = Some(tx);
        let s = s.clone();
        handles.push(rt.spawn(async move {
            let mut local = [0i64; 64];
            let mut left = total;
            let mut batch = Vec::with_capacity(65536);
            while left > 0 {
                left -= rx.recv_many(&mut batch, 65536).await;
                for m in batch.drain(..) {
                    local[(m.src & 63) as usize] += m.val as i64;
                    s.seen(m);
                }
            }
            for (g, v) in local.iter().enumerate() {
                s.totals[g].store(*v, Relaxed);
            }
        }));
    }

    pin(0);
    let start = s.now();
    let mut next = start;
    for m in 0..total {
        if interval != 0 {
            next += interval;
            while s.now() < next {}
        }
        let id = order[m] as usize;
        let (src, k) = ((id / each) as u32, (id % each) as u32);
        let t = if m % 64 == 0 { s.now() } else { 0 };
        let msg = Msg { src, val: src.wrapping_mul(2654435761).wrapping_add(k.wrapping_mul(40503)) % 1000, t };
        match &fan_in {
            Some(tx) => tx.blocking_send(msg).unwrap(),
            None => per_source[src as usize].blocking_send(msg).unwrap(),
        }
    }
    rt.block_on(async {
        for h in handles {
            h.await.unwrap(); // the wall
        }
    });
    let wall = s.now() - start;

    let checksum: i64 = s.totals.iter().enumerate().map(|(g, v)| (g as i64 + 1) * v.load(Relaxed)).sum();
    let mut lat: Vec<u32> = s.lat[..s.nlat.load(Relaxed) as usize].iter().map(|l| l.load(Relaxed)).collect();
    lat.sort_unstable();
    let mut u: libc::rusage = unsafe { std::mem::zeroed() };
    unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut u) };
    println!("{checksum} {:.2} {} {} {}", wall as f64 / 1e6, lat[lat.len() / 2], lat[lat.len() * 99 / 100], u.ru_maxrss);
}
