mod common;
use common::*;
use std::time::Instant;

fn run(rng: &mut Rng, name: &str, n: usize, repeat: usize) {
    let mut text = Vec::new();
    let mut spans = Vec::new();
    for _ in 0..n {
        let len = (5 + rng.next() % 16) as usize;
        spans.push((text.len(), len));
        for _ in 0..len {
            text.push(b'a' + (rng.next() % 26) as u8);
        }
    }
    let src: Vec<&[u8]> = spans.iter().map(|&(at, len)| &text[at..at + len]).collect();
    let mut h = 0u64;
    let t = Instant::now();
    for _ in 0..repeat {
        let mut work = src.clone();
        work.sort_unstable();
        h = work.iter().fold(0u64, |h, s| {
            h.wrapping_mul(1099511628211)
                .wrapping_add(s.len() as u64 * 1000 + s[0] as u64 * 7 + s[s.len() - 1] as u64)
        });
    }
    report(name, t, h as i64);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "chaines_petit", 100_000, 10);
    run(&mut rng, "chaines_grand", 3_000_000, 1);
}
