mod common;
use common::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::time::Instant;

fn run(rng: &mut Rng, name: &str, size: usize, ops: usize) {
    let mut heap = BinaryHeap::with_capacity(size + 1);
    for _ in 0..size {
        heap.push(Reverse((rng.next() % 1_000_000) as i64));
    }
    let mut answer = 0i64;
    let t = Instant::now();
    for _ in 0..ops {
        let Reverse(x) = heap.pop().unwrap();
        answer += x;
        heap.push(Reverse(x + 1 + (rng.next() % 100_000) as i64));
    }
    report(name, t, answer);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "file_petit", 1000, 10_000_000);
    run(&mut rng, "file_grand", 1_000_000, 10_000_000);
}
