// Same work as ensemble.zc with std's BTreeSet.
use std::collections::BTreeSet;
use std::time::Instant;

const KEYS: u64 = 1000000;
const OPS: u64 = 3000000;

fn next(rng: &mut u64) -> u64 {
    *rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *rng >> 31
}
fn draw(rng: &mut u64) -> i64 { (next(rng) % (2 * KEYS)) as i64 }
fn walk(s: &BTreeSet<i64>, h: &mut u64) {
    for &k in s {
        *h = h.wrapping_mul(31).wrapping_add(k as u64);
    }
}
fn report(name: &str, t: Instant, v: u64) {
    println!("{name}_ms: {}\n{name}: {}", t.elapsed().as_millis(), v as i64);
}

fn main() {
    let mut rng = 1u64;
    let mut s = BTreeSet::new();
    let t = Instant::now();
    let mut removed = 0u64;
    for _ in 0..OPS {
        let key = draw(&mut rng);
        if s.remove(&key) {
            removed += 1;
        } else {
            s.insert(key);
        }
    }
    let mut h = (s.len() as u64).wrapping_mul(1000003).wrapping_add(removed);
    walk(&s, &mut h);
    report("melange", t, h);

    let t = Instant::now();
    let mut hits = 0u64;
    for _ in 0..OPS {
        hits += s.contains(&draw(&mut rng)) as u64;
    }
    report("cherche", t, hits);

    let t = Instant::now();
    let mut h = 0u64;
    for _ in 0..(2 * OPS / KEYS + 1) {
        walk(std::hint::black_box(&s), &mut h);
    }
    report("parcours", t, h);

    let t = Instant::now();
    let mut h = 0u64;
    for _ in 0..(OPS / KEYS) {
        let mut f = BTreeSet::new();
        for i in 0..KEYS as i64 {
            f.insert(std::hint::black_box(i));
        }
        h = h.wrapping_mul(31).wrapping_add(f.len() as u64);
    }
    report("croissant", t, h);
}
