// Paper A uses this for test (e), plats (none of this is part of a proof). How to run it: see README.md of the paper folder.
//! Search for two different three-bridge tangles that cannot be told apart modulo a prime.
//!
//!     plat-collisions WORKERS STORED_LENGTH EXTRA RESERVE PRIME [PRIME ...]   (at most 4 primes)
//!
//! This is the fast version of `knot-tables/plats/plat_collisions_plan.py`; that file explains
//! the setting. In short: a braid word on six strands, placed on top of the three cups
//! (1,2), (3,4), (5,6), gives a vector of five polynomials in A, one for each picture of three
//! arcs without crossings. The program walks over all words breadth first and keeps one word
//! per vector (vectors that differ by a factor +-A^e count as the same). For every new vector
//! and every prime it looks up the vector modulo the prime, up to a factor c * A^e, among
//! all earlier vectors. A match is printed as
//!
//!     HIT prime w1 | w2
//!
//! with letters 1..5 for the generators and negative numbers for their inverses; the first
//! letter of a word is the one furthest from the cups. A match gives a knot whose Jones
//! polynomial is a single power of t modulo the prime: the plat closure of s2 s4 w2^-1 w1.
//!
//! Words of up to STORED_LENGTH letters (at most 15) are stored. If EXTRA is 1, the words
//! with one more letter are then only compared with the stored ones and not stored, which
//! costs no memory; pairs of two such words are not seen. RESERVE is the expected number of
//! vectors; the tables are given that size at the start so that they never have to grow
//! (growing needs the old and the new table at once). Memory is about 9 bytes per table
//! slot for the list of vectors and 17 per slot and prime, with up to twice RESERVE slots.
//! Vectors are told apart by a 64-bit hash value, so with a billion vectors a few may be
//! merged by mistake and lost; a reported pair is compared in full before it is printed.

use std::collections::hash_map::DefaultHasher;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// The keys of the tables are already hash values, so the tables use them as they are.
#[derive(Default)]
struct AsIs(u64);
impl Hasher for AsIs {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _bytes: &[u8]) {
        unreachable!("only u64 keys are used");
    }
    fn write_u64(&mut self, value: u64) {
        self.0 = value;
    }
}
type Keys = HashSet<u64, BuildHasherDefault<AsIs>>;
type Words = HashMap<u64, u64, BuildHasherDefault<AsIs>>;

/// Number of coefficients kept per polynomial; the power A^0 sits in the middle.
const WIDTH: usize = 160;
const MIDDLE: i32 = 80;
const DIAGRAMS: usize = 5;
const LETTERS: [i8; 10] = [1, -1, 2, -2, 3, -3, 4, -4, 5, -5];

/// A combination of the five pictures: coefficients of each power of A, and the range of
/// powers that can be non-zero.
#[derive(Clone)]
struct Vector {
    c: [[i64; WIDTH]; DIAGRAMS],
    low: i32,
    high: i32,
}

/// For generator i and picture d: the picture that results from putting a cap over a cup on
/// strands i, i+1 on top of d, and whether a closed loop appears.
struct Tables {
    cap: [[(usize, bool); DIAGRAMS]; 5],
    base: usize,
}

fn tables() -> Tables {
    // The five ways to join six points by arcs below a line without crossings.
    let pictures: [[usize; 6]; DIAGRAMS] = [
        [1, 0, 3, 2, 5, 4],
        [1, 0, 5, 4, 3, 2],
        [3, 2, 1, 0, 5, 4],
        [5, 2, 1, 4, 3, 0],
        [5, 4, 3, 2, 1, 0],
    ];
    let mut cap = [[(0usize, false); DIAGRAMS]; 5];
    for i in 0..5 {
        for d in 0..DIAGRAMS {
            let mut partner = pictures[d];
            if partner[i] == i + 1 {
                cap[i][d] = (d, true);
                continue;
            }
            let (a, b) = (partner[i], partner[i + 1]);
            partner[a] = b;
            partner[b] = a;
            partner[i] = i + 1;
            partner[i + 1] = i;
            let target = pictures.iter().position(|p| *p == partner).expect("the result is one of the five pictures");
            cap[i][d] = (target, false);
        }
    }
    Tables { cap, base: 0 }
}

/// Put one crossing on top: crossing = A^s * (nothing) + A^-s * (cap over cup), where a closed
/// loop has the value -A^2 - A^-2.
fn apply(t: &Tables, v: &Vector, letter: i8) -> Vector {
    let i = (letter.unsigned_abs() - 1) as usize;
    let s: i32 = if letter > 0 { 1 } else { -1 };
    let mut new = Vector { c: [[0; WIDTH]; DIAGRAMS], low: v.low - 3, high: v.high + 3 };
    assert!(new.low + MIDDLE >= 0 && new.high + MIDDLE < WIDTH as i32, "word too long for the polynomial width");
    for d in 0..DIAGRAMS {
        let (target, loops) = t.cap[i][d];
        for e in v.low..=v.high {
            let c = v.c[d][(e + MIDDLE) as usize];
            if c == 0 {
                continue;
            }
            new.c[d][(e + s + MIDDLE) as usize] += c;
            if loops {
                new.c[target][(e - s + 2 + MIDDLE) as usize] -= c;
                new.c[target][(e - s - 2 + MIDDLE) as usize] -= c;
            } else {
                new.c[target][(e - s + MIDDLE) as usize] += c;
            }
        }
    }
    new
}

fn start(t: &Tables) -> Vector {
    let mut v = Vector { c: [[0; WIDTH]; DIAGRAMS], low: 0, high: 0 };
    v.c[t.base][MIDDLE as usize] = 1;
    v
}

/// A word is packed four bits per letter, the first letter (furthest from the cups) lowest.
fn unpack(word: u64, length: usize) -> Vec<i8> {
    (0..length).map(|k| LETTERS[((word >> (4 * k)) & 15) as usize]).collect()
}

fn vector_of(t: &Tables, word: u64, length: usize) -> Vector {
    let mut v = start(t);
    // The last letter sits next to the cups, so it acts first.
    for letter in unpack(word, length).into_iter().rev() {
        v = apply(t, &v, letter);
    }
    v
}

/// The non-zero coefficients in a fixed order (power of A first, then picture), with powers
/// counted from the lowest one. `modulus` 0 means the integers.
fn entries(v: &Vector, modulus: i64) -> Vec<(i32, usize, i64)> {
    let mut out = Vec::new();
    for e in v.low..=v.high {
        for d in 0..DIAGRAMS {
            let mut c = v.c[d][(e + MIDDLE) as usize];
            if modulus != 0 {
                c = c.rem_euclid(modulus);
            }
            if c != 0 {
                out.push((e, d, c));
            }
        }
    }
    if let Some(&(low, _, _)) = out.first() {
        for entry in out.iter_mut() {
            entry.0 -= low;
        }
    }
    out
}

fn inverse_modulo(a: i64, p: i64) -> i64 {
    let mut result = 1;
    let mut base = a.rem_euclid(p);
    let mut exponent = p - 2;
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = result * base % p;
        }
        base = base * base % p;
        exponent >>= 1;
    }
    result
}

/// The vector up to a factor +-A^e (modulus 0) or c * A^e (modulus p): the first coefficient
/// is made 1 (or positive over the integers).
fn canonical(v: &Vector, modulus: i64) -> Vec<(i32, usize, i64)> {
    let mut list = entries(v, modulus);
    if let Some(&(_, _, first)) = list.first() {
        if modulus == 0 {
            if first < 0 {
                for entry in list.iter_mut() {
                    entry.2 = -entry.2;
                }
            }
        } else {
            let inverse = inverse_modulo(first, modulus);
            for entry in list.iter_mut() {
                entry.2 = entry.2 * inverse % modulus;
            }
        }
    }
    list
}

fn hash(list: &[(i32, usize, i64)], seed: u64) -> u64 {
    let mut h = DefaultHasher::new();
    h.write_u64(seed);
    for &(e, d, c) in list {
        h.write_i32(e);
        h.write_u8(d as u8);
        h.write_i64(c);
    }
    h.finish()
}

/// What a worker reports for one new candidate vector.
struct Candidate {
    exact: u64,
    reduced: [u64; 4],
    word: u64,
}

fn show(word: u64, length: usize) -> String {
    unpack(word, length).iter().map(|l| l.to_string()).collect::<Vec<_>>().join(" ")
}

/// A stored word carries its length in the top four bits.
fn stored(word: u64, length: usize) -> u64 {
    word | ((length as u64) << 60)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 6 {
        eprintln!("usage: plat-collisions WORKERS STORED_LENGTH EXTRA RESERVE PRIME [PRIME ...]");
        std::process::exit(2);
    }
    let workers: usize = args[1].parse().unwrap();
    let stored_length: usize = args[2].parse().unwrap();
    let extra: usize = args[3].parse().unwrap();
    let reserve: usize = args[4].parse().unwrap();
    let primes: Vec<i64> = args[5..].iter().map(|a| a.parse().unwrap()).collect();
    assert!(primes.len() <= 4 && stored_length <= 15 && extra <= 1, "at most 4 primes, 15 stored letters, 1 extra level");
    let t = tables();

    let first = start(&t);
    let mut seen: Keys = Keys::with_capacity_and_hasher(reserve, Default::default());
    seen.insert(hash(&canonical(&first, 0), 1));
    // For each prime: vector modulo the prime -> the first word that gave it.
    let mut by_prime: Vec<Words> = primes.iter().map(|_| Words::with_capacity_and_hasher(reserve, Default::default())).collect();
    for (k, &p) in primes.iter().enumerate() {
        by_prime[k].insert(hash(&canonical(&first, p), 3), stored(0, 0));
    }
    let mut hits = vec![0u64; primes.len()];
    let mut dropped = 0u64;
    let mut frontier: Vec<u64> = vec![0];

    for length in 1..=stored_length + extra {
        let only_compare = length > stored_length;
        let mut next: Vec<u64> = Vec::new();
        // Parents are handled in batches so that the list of candidates stays small.
        for batch in frontier.chunks(4_000_000) {
            let piece = (batch.len() + workers - 1) / workers;
            let mut found: Vec<Vec<Candidate>> = Vec::new();
            std::thread::scope(|scope| {
                let handles: Vec<_> = batch
                    .chunks(piece.max(1))
                    .map(|part| {
                        let (t, primes, seen, by_prime) = (&t, &primes, &seen, &by_prime);
                        scope.spawn(move || {
                            let mut out = Vec::new();
                            for &word in part {
                                let parent = vector_of(t, word, length - 1);
                                let first_letter = if length > 1 { LETTERS[(word & 15) as usize] } else { 0 };
                                for (code, &letter) in LETTERS.iter().enumerate() {
                                    // Undoing the first letter leads back to a shorter word.
                                    if letter == -first_letter {
                                        continue;
                                    }
                                    let child = apply(t, &parent, letter);
                                    let exact = hash(&canonical(&child, 0), 1);
                                    // The tables do not change while the workers run, so a
                                    // vector already stored can be dropped here.
                                    if seen.contains(&exact) {
                                        continue;
                                    }
                                    let mut reduced = [0u64; 4];
                                    let mut wanted = !only_compare;
                                    for (k, &p) in primes.iter().enumerate() {
                                        reduced[k] = hash(&canonical(&child, p), 3);
                                        wanted |= by_prime[k].contains_key(&reduced[k]);
                                    }
                                    // On the level that is only compared, a vector matters
                                    // only if it agrees with a stored one modulo some prime.
                                    if wanted {
                                        out.push(Candidate { exact, reduced, word: (word << 4) | code as u64 });
                                    }
                                }
                            }
                            out
                        })
                    })
                    .collect();
                for handle in handles {
                    found.push(handle.join().unwrap());
                }
            });
            for candidate in found.into_iter().flatten() {
                // When the tables are full, further vectors are compared but not stored, so
                // that the tables never grow beyond the memory planned for them.
                let full = seen.len() >= reserve;
                if full {
                    // The same vector may have been stored earlier in this batch.
                    if seen.contains(&candidate.exact) {
                        continue;
                    }
                    dropped += 1;
                } else if !seen.insert(candidate.exact) {
                    continue;
                }
                let only_compare = only_compare || full;
                if !only_compare {
                    next.push(candidate.word);
                }
                for (k, &p) in primes.iter().enumerate() {
                    match by_prime[k].get(&candidate.reduced[k]) {
                        Some(&other) => {
                            // Compare the two vectors in full, so that a chance agreement of
                            // the 64-bit hash values is not reported.
                            let (other_word, other_length) = (other & ((1 << 60) - 1), (other >> 60) as usize);
                            let a = canonical(&vector_of(&t, candidate.word, length), p);
                            let b = canonical(&vector_of(&t, other_word, other_length), p);
                            if a == b {
                                hits[k] += 1;
                                if hits[k] <= 5000 {
                                    println!("HIT {} {} | {}", p, show(candidate.word, length), show(other_word, other_length));
                                }
                            }
                        }
                        None => {
                            if !only_compare {
                                by_prime[k].insert(candidate.reduced[k], stored(candidate.word, length));
                            }
                        }
                    }
                }
            }
        }
        let hit_text: Vec<String> = primes.iter().zip(&hits).map(|(p, h)| format!("{} modulo {}", h, p)).collect();
        let line = if only_compare {
            format!("length {} (compared only, not stored): hits so far: {}", length, hit_text.join(", "))
        } else {
            format!("length {}: {} new vectors, {} in all, hits so far: {}", length, next.len(), seen.len(), hit_text.join(", "))
        };
        println!("{}", line);
        eprintln!("{}", line);
        if dropped > 0 {
            println!("tables full: {} vectors were compared but not stored", dropped);
        }
        frontier = next;
    }
}
