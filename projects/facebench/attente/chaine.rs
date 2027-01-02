use std::io::BufRead;

fn main() {
    let mode = std::env::args().nth(1).unwrap();
    match mode.as_str() {
        "lente" => {
            let mut v = 0u64;
            for _ in 0..100 {
                for _ in 0..20 {
                    println!("{v} {}", v * 7919 % 1000);
                    v += 1;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        }
        "rapide" => {
            for v in 0..2_000_000u64 {
                println!("{v} {}", v * 7919 % 1000);
            }
        }
        "filtre" => {
            for line in std::io::stdin().lock().lines() {
                let line = line.unwrap();
                let key: u64 = line.split(' ').next().unwrap().parse().unwrap();
                if key % 4 == 0 {
                    println!("{line}");
                }
            }
        }
        _ => {
            let (mut n, mut sum) = (0u64, 0u64);
            for line in std::io::stdin().lock().lines() {
                sum += line.unwrap().split(' ').nth(1).unwrap().parse::<u64>().unwrap();
                if n % 100 == 0 {
                    println!("{} {sum}", n + 1);
                }
                n += 1;
            }
            println!("total {n} {sum}");
        }
    }
}
