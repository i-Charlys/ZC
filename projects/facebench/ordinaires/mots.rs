mod common;
use common::*;
use std::collections::HashMap;
use std::time::Instant;

fn run(rng: &mut Rng, name: &str, words: usize, vocab: u64, repeat: usize) {
    let voc: Vec<Vec<u8>> = (0..vocab)
        .map(|_| {
            let len = 3 + rng.next() % 10;
            (0..len).map(|_| b'a' + (rng.next() % 26) as u8).collect()
        })
        .collect();
    let mut text = Vec::new();
    for _ in 0..words {
        let w = (rng.next() % vocab) as usize;
        text.extend_from_slice(&voc[w]);
        text.push(b' ');
    }
    let mut answer = 0i64;
    let t = Instant::now();
    for _ in 0..repeat {
        let mut counts: HashMap<&[u8], i64> = HashMap::new();
        for word in text.split(|&c| c == b' ').filter(|w| !w.is_empty()) {
            *counts.entry(word).or_insert(0) += 1;
        }
        answer = counts.len() as i64 + counts.iter().map(|(w, &n)| n * n * w.len() as i64).sum::<i64>();
    }
    report(name, t, answer);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "mots_petit", 1_000_000, 1000, 10);
    run(&mut rng, "mots_grand", 20_000_000, 500_000, 1);
}
