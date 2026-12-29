// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Kauffman bracket of a large knot drawing, with coefficients reduced modulo two primes.
//!
//!     big-bracket < knots.txt
//!
//! Each input line is `name,` followed by a planar diagram code written as 4 numbers per
//! crossing, separated by spaces, with the arcs numbered 1, 2, 3, ... along the knot. For
//! each knot and each of two primes just below 2^31 the program writes
//!     name,prime,sum of crossing signs,lowest power of A|coefficients
//! where the coefficients are those of the bracket polynomial in A, reduced modulo the
//! prime, for consecutive powers of A.
//!
//! Why it exists: the glued knots with hundreds of crossings are too large for the other
//! bracket program (64 crossings, 64-bit numbers), so only Regina had computed their Jones
//! polynomials. This program shares no code with Regina. Working modulo a prime keeps the
//! numbers small; agreement on every coefficient modulo two primes is a strong check.
//!
//! Method: the crossings are taken in the order given. After each, the program holds one
//! polynomial for every way the arcs cut so far can be joined up in pairs. A crossing is
//! opened both ways, with weights A and 1/A, and a closed loop multiplies by -A^2 - A^-2.
//! Arc 1 is cut open, so that at the end exactly one pairing is left (its two ends) and its
//! polynomial is the bracket with the unknot counted as 1.

use std::collections::HashMap;
use std::io::{self, BufRead};

const PRIMES: [u64; 2] = [2_147_483_647, 2_147_483_629];

/// The arcs cut so far, joined up in pairs: (smaller, larger), in increasing order.
type Pairing = Vec<(u32, u32)>;

fn partner(pairing: &Pairing, arc: u32) -> Option<u32> {
    pairing.iter().find_map(|&(a, b)| if a == arc { Some(b) } else if b == arc { Some(a) } else { None })
}

fn remove(pairing: &mut Pairing, a: u32, b: u32) {
    let pair = (a.min(b), a.max(b));
    pairing.retain(|&item| item != pair);
}

/// Join arcs x and y inside a crossing. Returns true if this closes a loop.
fn join(pairing: &mut Pairing, x: u32, y: u32) -> bool {
    if x == y {
        return true;
    }
    match (partner(pairing, x), partner(pairing, y)) {
        (None, None) => pairing.push((x.min(y), x.max(y))),
        (Some(p), None) => {
            remove(pairing, x, p);
            pairing.push((p.min(y), p.max(y)));
        }
        (None, Some(q)) => {
            remove(pairing, y, q);
            pairing.push((x.min(q), x.max(q)));
        }
        (Some(p), Some(q)) => {
            if p == y {
                remove(pairing, x, y);
                return true;
            }
            remove(pairing, x, p);
            remove(pairing, y, q);
            pairing.push((p.min(q), p.max(q)));
        }
    }
    pairing.sort_unstable();
    false
}

/// `poly` times A^shift times (-A^2 - A^-2)^loops, added into `target`, modulo `prime`.
fn add_into(target: &mut [u64], poly: &[u64], shift: i64, loops: u32, prime: u64) {
    let mut current: Vec<u64> = vec![0; poly.len()];
    for (place, &value) in poly.iter().enumerate() {
        if value != 0 {
            current[(place as i64 + shift) as usize] = value;
        }
    }
    for _ in 0..loops {
        let mut next: Vec<u64> = vec![0; poly.len()];
        for (place, &value) in current.iter().enumerate() {
            if value != 0 {
                let minus = prime - value;
                next[place + 2] = (next[place + 2] + minus) % prime;
                next[place - 2] = (next[place - 2] + minus) % prime;
            }
        }
        current = next;
    }
    for (cell, value) in target.iter_mut().zip(current) {
        *cell = (*cell + value) % prime;
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.expect("cannot read the input");
        let Some((name, numbers)) = line.split_once(',') else { continue };
        let numbers: Vec<u32> = numbers.split_whitespace().map(|x| x.parse().expect("bad number")).collect();
        let crossings = numbers.len() / 4;
        let arcs = 2 * crossings as u32;
        // The sign of a crossing: whether the upper strand runs from position 1 to position 3.
        let mut signs = 0i64;
        for crossing in numbers.chunks(4) {
            signs += if crossing[3] == crossing[1] % arcs + 1 { 1 } else { -1 };
        }
        // Cut arc 1: its second appearance gets a label of its own.
        let mut code = numbers.clone();
        let second = code.iter().rposition(|&arc| arc == 1).expect("arc 1 is missing");
        code[second] = arcs + 1;
        // Powers of A from -(3n + 4) to 3n + 4 are enough: each crossing changes the power
        // by 1 and each loop by 2, and there are at most n loops.
        let offset = 3 * crossings as i64 + 4;
        let length = (2 * offset + 1) as usize;
        for prime in PRIMES {
            let mut states: HashMap<Pairing, Vec<u64>> = HashMap::new();
            let mut start = vec![0u64; length];
            start[offset as usize] = 1;
            states.insert(Vec::new(), start);
            let mut most = 0;
            for crossing in code.chunks(4) {
                let (a, b, c, d) = (crossing[0], crossing[1], crossing[2], crossing[3]);
                let mut next: HashMap<Pairing, Vec<u64>> = HashMap::new();
                for (pairing, poly) in &states {
                    for (joins, shift) in [([(a, b), (c, d)], 1i64), ([(a, d), (b, c)], -1i64)] {
                        let mut opened = pairing.clone();
                        let mut loops = 0;
                        for (x, y) in joins {
                            if join(&mut opened, x, y) {
                                loops += 1;
                            }
                        }
                        let target = next.entry(opened).or_insert_with(|| vec![0u64; length]);
                        add_into(target, poly, shift, loops, prime);
                    }
                }
                states = next;
                most = most.max(states.len());
            }
            assert!(states.len() == 1, "{}: the code is not one closed loop", name);
            let poly = states.into_values().next().unwrap();
            let low = poly.iter().position(|&v| v != 0).unwrap_or(0);
            let high = poly.iter().rposition(|&v| v != 0).unwrap_or(0);
            let text: Vec<String> = poly[low..=high].iter().map(|v| v.to_string()).collect();
            println!("{},{},{},{}|{}", name, prime, signs, low as i64 - offset, text.join(" "));
            eprintln!("{}: {} crossings, at most {} pairings held at once", name, crossings, most);
        }
    }
}
