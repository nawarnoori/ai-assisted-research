// Count the Jones polynomials modulo p of prime alternating knots with exactly c crossings.
// usage: D8_census P < lines "name,g,low|coefficients" ; a knot counts as alternating when the name says so
// ("..a..", or Rolfsen numbering handled by width: a prime knot with c crossings has width c exactly when alternating).
// Prints for each c: knots, bound per lowest power a, and for each a the number of different polynomials (with mirror images).
//
// Used in: Section 5.2, the answer to the question on alternating knots for 15 to 19 crossings.
// Build: rustc -O D8_census.rs. Run: cat jones_*.csv | ./D8_census 2 > D8_census_mod2.out
// (see ../../README.md for how the input files are made). The argument 2 is the prime.
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{self, BufRead};
fn main() {
    let p: i64 = std::env::args().nth(1).unwrap().parse().unwrap();
    let list = std::env::args().nth(2).is_some();
    let mut sets: HashMap<(usize, i32), HashSet<u64>> = HashMap::new();
    let mut knots: BTreeMap<usize, u64> = BTreeMap::new();
    let stdin = io::stdin();
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let mut it = line.splitn(3, ',');
        let name = it.next().unwrap(); it.next();
        let (low, cs) = it.next().unwrap().split_once('|').unwrap();
        let digits: String = name.chars().take_while(|c| c.is_ascii_digit()).collect();
        let c: usize = digits.parse().unwrap();
        let v: Vec<i64> = cs.split(' ').map(|x| x.parse().unwrap()).collect();
        let w = v.len() - 1;
        if name.contains('a') && w != c { panic!("alternating knot with the wrong width: {}", line); }
        if w != c { continue; }
        let r: Vec<u64> = v.iter().map(|x| x.rem_euclid(p) as u64).collect();
        assert!(r[0] != 0 && r[w] != 0);
        let low: i32 = low.parse().unwrap();
        *knots.entry(c).or_default() += 1;
        let k1 = r.iter().fold(0u64, |s, x| s * p as u64 + x);
        let k2 = r.iter().rev().fold(0u64, |s, x| s * p as u64 + x);
        sets.entry((c, low)).or_default().insert(k1);
        sets.entry((c, -(low + c as i32))).or_default().insert(k2);
    }
    for (c, n) in &knots {
        let mut a: Vec<(i32, usize)> = sets.iter().filter(|(k, _)| k.0 == *c).map(|(k, s)| (k.1, s.len())).collect();
        a.sort();
        println!("c {} knots {} by a {:?}", c, n, a);
    }
    if list { for ((c, a), s) in &sets { for x in s { println!("L {} {} {}", c, a, x); } } }
}
