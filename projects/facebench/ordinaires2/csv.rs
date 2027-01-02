mod common;
use common::*;
use std::io::Write;
use std::time::Instant;

fn run(rng: &mut Rng, name: &str, rows: u64, repeat: usize) {
    let mut text = Vec::new();
    for i in 0..rows {
        let cat = rng.next() % 100;
        let units = rng.next() % 1000;
        let cents = rng.next() % 100;
        let qty = 1 + rng.next() % 50;
        writeln!(text, "{i},{cat},{units}.{cents:02},{qty}").unwrap();
    }
    let text = String::from_utf8(text).unwrap();
    let mut answer = 0u64;
    let t = Instant::now();
    for _ in 0..repeat {
        let mut sum = [0.0f64; 100];
        let mut ids = 0u64;
        for line in text.lines() {
            let mut fields = line.split(',');
            ids += fields.next().unwrap().parse::<u64>().unwrap();
            let cat: usize = fields.next().unwrap().parse().unwrap();
            let price: f64 = fields.next().unwrap().parse().unwrap();
            let qty: u32 = fields.next().unwrap().parse().unwrap();
            sum[cat] += price * qty as f64;
        }
        answer = ids;
        for s in sum {
            answer = answer.wrapping_mul(31).wrapping_add((s * 100.0 + 0.5) as u64);
        }
        answer &= 0xffff_ffff_ffff;
    }
    report(name, t, answer as i64);
}

fn main() {
    let mut rng = Rng(1);
    run(&mut rng, "csv_petit", 100_000, 10);
    run(&mut rng, "csv_grand", 3_000_000, 1);
}
