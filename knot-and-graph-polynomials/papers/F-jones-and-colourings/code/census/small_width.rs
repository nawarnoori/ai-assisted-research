// Lists the different Jones polynomials modulo 3 of width at most 10 that occur in tables of knots (Section 6).
// Build: rustc -O -o small_width small_width.rs
// Run:   ./small_width FILE... > polynomials.txt
//
// Two line formats are read, one knot for each line:
//   NAME,g,LOW|c0 c1 c2 ...     integer coefficients of t^LOW, t^(LOW+1), ... (the column g is not used)
//   3,LOW,DIGITS,NAME           the polynomial already reduced modulo 3 (lines that begin with another prime are skipped)
// For each different polynomial the program writes: lowest power, digits, number of lines, name of the first knot.
// The number of lines is written to the standard error, for a comparison with the known number of knots.
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader};
fn main() {
    let mut kept: BTreeMap<(i32, Vec<u8>), (u64, String)> = BTreeMap::new();
    for path in std::env::args().skip(1) {
        let mut file = BufReader::with_capacity(1 << 20, std::fs::File::open(&path).expect(&path));
        let (mut line, mut lines) = (String::new(), 0u64);
        loop {
            line.clear();
            if file.read_line(&mut line).unwrap() == 0 { break; }
            let text = line.trim_end();
            let (name, low, digits): (&str, i32, Vec<u8>) = if let Some((head, tail)) = text.split_once('|') {
                let mut h = head.split(',');
                let name = h.next().unwrap(); h.next();
                (name, h.next().unwrap().parse().unwrap(),
                 tail.split(' ').map(|c| c.parse::<i64>().unwrap().rem_euclid(3) as u8).collect())
            } else {
                let mut h = text.split(',');
                if h.next() != Some("3") { continue; }
                let low = h.next().unwrap().parse().unwrap();
                let digits = h.next().unwrap().bytes().map(|b| b - b'0').collect();
                (h.next().unwrap(), low, digits)
            };
            lines += 1;
            let first = digits.iter().position(|&c| c != 0).unwrap();
            let last = digits.iter().rposition(|&c| c != 0).unwrap();
            if last - first <= 10 {
                kept.entry((low + first as i32, digits[first..=last].to_vec())).or_insert((0, name.to_string())).0 += 1;
            }
        }
        eprintln!("{} {} lines", path.rsplit('/').next().unwrap(), lines);
    }
    for ((low, digits), (count, name)) in &kept {
        println!("{} {} {} {}", low, digits.iter().map(|d| (b'0' + d) as char).collect::<String>(), count, name);
    }
}
