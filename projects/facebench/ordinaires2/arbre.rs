mod common;
use common::*;
use std::collections::BTreeSet;
use std::time::Instant;

fn run(rng: &mut Rng, name: &str, keys: u64, ops: usize) {
    let mut set = BTreeSet::new();
    let mut removed = 0u64;
    let t = Instant::now();
    for _ in 0..ops {
        let key = (rng.next() % (2 * keys)) as i64;
        let _priority = rng.next();
        if set.remove(&key) {
            removed += 1;
        } else {
            set.insert(key);
        }
    }
    let mut h = (set.len() as u64).wrapping_mul(1000003).wrapping_add(removed);
    for &key in &set {
        h = h.wrapping_mul(31).wrapping_add(key as u64);
    }
    drop(set);
    report(name, t, h as i64);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "arbre_petit", 1000, 3_000_000);
    run(&mut rng, "arbre_grand", 1_000_000, 3_000_000);
}
