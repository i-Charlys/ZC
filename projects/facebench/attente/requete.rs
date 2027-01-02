fn main() {
    let args: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&args[1]).unwrap();
    let (mut count, mut sum) = (0u64, 0u64);
    for line in text.lines() {
        let mut fields = line.split(',');
        let _id = fields.next();
        if fields.next() == Some(args[2].as_str()) {
            count += 1;
            sum += fields.next().unwrap().parse::<u64>().unwrap();
        }
    }
    println!("{count} {sum}");
}
