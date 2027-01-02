// Same work as table.zc with std's BTreeMap.
use std::collections::BTreeMap;
use std::time::Instant;

const KEYS: u64 = 1000000;
const OPS: u64 = 3000000;

fn next(rng: &mut u64) -> u64 {
    *rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *rng >> 31
}
fn draw(rng: &mut u64) -> i64 { (next(rng) % (2 * KEYS)) as i64 }
fn report(name: &str, t: Instant, v: u64) {
    println!("{name}_ms: {}\n{name}: {}", t.elapsed().as_millis(), v as i64);
}

fn main() {
    let mut rng = 1u64;
    let mut m = BTreeMap::new();
    let t = Instant::now();
    for _ in 0..OPS {
        *m.entry(draw(&mut rng)).or_insert(0i64) += 1;
    }
    report("compte", t, m.len() as u64);

    let t = Instant::now();
    let mut total = 0u64;
    for _ in 0..OPS / 30 {
        let lo = draw(&mut rng);
        for (_, &v) in m.range(lo..=lo + 200) {
            total = total.wrapping_add(v as u64);
        }
    }
    report("intervalle", t, total);
}
