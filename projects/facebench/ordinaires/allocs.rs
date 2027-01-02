mod common;
use common::*;
use std::time::Instant;

struct Node {
    key: i64,
    next: Option<Box<Node>>,
}

fn run(rng: &mut Rng, name: &str, keys: usize, ops: usize) {
    let cap = keys.next_power_of_two();
    let mut table: Vec<Option<Box<Node>>> = (0..cap).map(|_| None).collect();
    let (mut live, mut removed) = (0i64, 0i64);
    let t = Instant::now();
    for _ in 0..ops {
        let key = (rng.next() % (2 * keys as u64)) as i64;
        let mut at = &mut table[key as usize & (cap - 1)];
        while at.as_ref().is_some_and(|n| n.key != key) {
            at = &mut at.as_mut().unwrap().next;
        }
        match at.take() {
            Some(gone) => {
                *at = gone.next;
                live -= 1;
                removed += 1;
            }
            None => {
                *at = Some(Box::new(Node { key, next: None }));
                live += 1;
            }
        }
    }
    let mut answer = live + removed * 1000;
    for slot in &mut table {
        let mut n = slot.take();
        while let Some(node) = n {
            answer += node.key;
            n = node.next;
        }
    }
    report(name, t, answer);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "allocs_petit", 10_000, 10_000_000);
    run(&mut rng, "allocs_grand", 2_000_000, 10_000_000);
}
