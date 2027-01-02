use std::time::Instant;

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 31
    }
}

pub fn report(name: &str, t: Instant, v: i64) {
    println!("{name}_ms: {}\n{name}: {v}", t.elapsed().as_millis());
}
