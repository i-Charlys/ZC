use std::io::{BufRead, BufReader};

fn main() {
    let list = std::fs::File::open(std::env::args().nth(1).unwrap()).unwrap();
    let word = std::env::args().nth(2).unwrap();
    let mut found = 0;
    for path in BufReader::new(list).lines() {
        let path = path.unwrap();
        let file = BufReader::new(std::fs::File::open(&path).unwrap());
        for (no, line) in file.lines().enumerate() {
            let line = line.unwrap();
            if line.contains(&word) {
                println!("{path}:{}:{line}", no + 1);
                found += 1;
            }
        }
    }
    println!("total {found}");
}
