// Paper A uses this for test (e), plats (none of this is part of a proof). How to run it: see README.md of the paper folder.
//! Search for two different three-bridge tangles that cannot be told apart modulo a prime.
//!
//!     plat-deep WORKERS STORED_LENGTH EXTRA RESERVE PRIME [PRIME ...]   (at most 4 primes)
//!
//! This is `plat-orbits` with two changes. The hash values of a vector and its images are
//! computed in one pass without building lists, which is several times faster. And after
//! the stored levels, EXTRA further letters (up to 3) are tried by the worker threads on
//! their own: every word made from a stored word of full length by adding letters is
//! compared with the stored vectors and with its own images, and nothing is stored. Pairs
//! of two such longer words are not seen, except a word with its own image.
//!
//! `plat-orbits` in turn is `plat-collisions` with one change: vectors that are images of each other under
//! the two symmetries of the setting are stored once. The symmetries are the half turn
//! about the vertical axis (generator i becomes generator 6 - i) and the mirror image
//! (every crossing is exchanged, A becomes 1/A). This divides the memory by almost 4, which
//! pays for one more letter. A printed pair "HIT prime w1 | w2" already has the symmetry
//! applied to w2, so it means the same as in `plat-collisions`.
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
//! Words of up to STORED_LENGTH letters (at most 16) are stored. If EXTRA is 1, the words
//! with one more letter are then only compared with the stored ones and not stored, which
//! costs no memory; pairs of two such words are not seen. RESERVE is the expected number of
//! vectors; the tables are given that size at the start so that they never have to grow
//! (growing needs the old and the new table at once). Memory is about 9 bytes per table
//! slot for the list of vectors and 17 per slot and prime, with up to twice RESERVE slots.
//! Vectors are told apart by a 64-bit hash value, so with a billion vectors a few may be
//! merged by mistake and lost; a reported pair is compared in full before it is printed.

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
    /// The picture that each picture becomes under the half turn (point k goes to 5 - k).
    turned: [usize; DIAGRAMS],
    /// One fixed random number below 2^61 - 1 for each place (power of A, picture).
    weights: Vec<u64>,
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
    let mut turned = [0usize; DIAGRAMS];
    for d in 0..DIAGRAMS {
        let mut partner = [0usize; 6];
        for k in 0..6 {
            partner[5 - k] = 5 - pictures[d][k];
        }
        turned[d] = pictures.iter().position(|p| *p == partner).unwrap();
    }
    let weights: Vec<u64> = (0..(WIDTH * DIAGRAMS) as u64).map(|k| scramble(k.wrapping_mul(0x2545f4914f6cdd1d) + 7) % M61).collect();
    Tables { cap, base: 0, turned, weights }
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

/// The image of a vector under symmetry number g: bit 0 is the half turn, bit 1 the mirror.
fn image(t: &Tables, v: &Vector, g: usize) -> Vector {
    let mut out = Vector { c: [[0; WIDTH]; DIAGRAMS], low: v.low, high: v.high };
    if g & 2 != 0 {
        out.low = -v.high;
        out.high = -v.low;
    }
    for d in 0..DIAGRAMS {
        let target = if g & 1 != 0 { t.turned[d] } else { d };
        for e in v.low..=v.high {
            let c = v.c[d][(e + MIDDLE) as usize];
            if c != 0 {
                let e2 = if g & 2 != 0 { -e } else { e };
                out.c[target][(e2 + MIDDLE) as usize] = c;
            }
        }
    }
    out
}

/// The same symmetry applied to a letter of a word.
fn image_letter(letter: i8, g: usize) -> i8 {
    let mut l = letter;
    if g & 1 != 0 {
        l = l.signum() * (6 - l.abs());
    }
    if g & 2 != 0 {
        l = -l;
    }
    l
}

const M61: u64 = (1 << 61) - 1;

/// Product modulo the prime 2^61 - 1.
fn mul61(a: u64, b: u64) -> u64 {
    let x = a as u128 * b as u128;
    let r = (x & M61 as u128) as u64 + (x >> 61) as u64;
    if r >= M61 { r - M61 } else { r }
}

/// A fixed scrambling of 64 bits, so that hash values are spread evenly.
fn scramble(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

/// The hash values of the four images of a vector, each taken up to a factor +-A^e
/// (modulus 0) or c * A^e (modulus p). A hash value is the sum of coefficient times a fixed
/// random weight for its place, where places are counted from the lowest power of the image
/// and the coefficients are scaled so that the first one is 1 (or positive). Equal images
/// get equal values; this replaces the lists of `canonical`, which give the same classes.
fn image_hashes(t: &Tables, v: &Vector, modulus: i64, seed: u64) -> [u64; 4] {
    let reduce = |c: i64| if modulus == 0 { c } else { c.rem_euclid(modulus) };
    let (mut min_e, mut max_e) = (i32::MAX, i32::MIN);
    for e in v.low..=v.high {
        for d in 0..DIAGRAMS {
            if reduce(v.c[d][(e + MIDDLE) as usize]) != 0 {
                if min_e == i32::MAX {
                    min_e = e;
                }
                max_e = e;
            }
        }
    }
    if min_e == i32::MAX {
        return [scramble(seed); 4];
    }
    // The first coefficient of each image: lowest power (highest for the mirror images),
    // and among the pictures there the one that comes first after the half turn, if any.
    let mut scale = [0i64; 4];
    for g in 0..4 {
        let e = if g & 2 != 0 { max_e } else { min_e };
        let mut best = (usize::MAX, 0i64);
        for d in 0..DIAGRAMS {
            let x = reduce(v.c[d][(e + MIDDLE) as usize]);
            let place = if g & 1 != 0 { t.turned[d] } else { d };
            if x != 0 && place < best.0 {
                best = (place, x);
            }
        }
        scale[g] = if modulus == 0 { best.1.signum() } else { inverse_modulo(best.1, modulus) };
    }
    let mut h = [0u64; 4];
    for e in min_e..=max_e {
        for d in 0..DIAGRAMS {
            let x = reduce(v.c[d][(e + MIDDLE) as usize]);
            if x == 0 {
                continue;
            }
            for g in 0..4 {
                let place = if g & 1 != 0 { t.turned[d] } else { d };
                let step = if g & 2 != 0 { max_e - e } else { e - min_e } as usize;
                let y = if modulus == 0 {
                    let s = x * scale[g];
                    if s >= 0 { s as u64 % M61 } else { M61 - (s.unsigned_abs() % M61) }
                } else {
                    (x * scale[g] % modulus) as u64
                };
                let sum = h[g] + mul61(y, t.weights[step * DIAGRAMS + place]);
                h[g] = if sum >= M61 { sum - M61 } else { sum };
            }
        }
    }
    [scramble(h[0] ^ seed), scramble(h[1] ^ seed), scramble(h[2] ^ seed), scramble(h[3] ^ seed)]
}

/// The smallest hash value among the four images, so that it is the same for a whole orbit.
fn orbit_hash(t: &Tables, v: &Vector, modulus: i64, seed: u64) -> u64 {
    image_hashes(t, v, modulus, seed).into_iter().min().unwrap()
}

fn start(t: &Tables) -> Vector {
    let mut v = Vector { c: [[0; WIDTH]; DIAGRAMS], low: 0, high: 0 };
    v.c[t.base][MIDDLE as usize] = 1;
    v
}

/// A word is packed as a number in base 10, one digit per letter, the first letter
/// (furthest from the cups) lowest. Seventeen letters fit below 2^57.
fn unpack(word: u64, length: usize) -> Vec<i8> {
    let mut rest = word;
    (0..length)
        .map(|_| {
            let letter = LETTERS[(rest % 10) as usize];
            rest /= 10;
            letter
        })
        .collect()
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

/// What a worker reports for one new candidate vector.
struct Candidate {
    exact: u64,
    reduced: [u64; 4],
    word: u64,
    /// For each prime: a symmetry g (1, 2 or 3) such that the vector and its image under g
    /// agree modulo the prime but not over the integers, or 0 if there is none.
    own_image: [u8; 4],
}

fn show(word: u64, length: usize) -> String {
    unpack(word, length).iter().map(|l| l.to_string()).collect::<Vec<_>>().join(" ")
}

/// A stored word carries its length in the bits from 58 upwards.
fn stored(word: u64, length: usize) -> u64 {
    word | ((length as u64) << 58)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 6 {
        eprintln!("usage: plat-deep WORKERS STORED_LENGTH EXTRA RESERVE PRIME [PRIME ...]");
        std::process::exit(2);
    }
    let workers: usize = args[1].parse().unwrap();
    let stored_length: usize = args[2].parse().unwrap();
    let extra: usize = args[3].parse().unwrap();
    let reserve: usize = args[4].parse().unwrap();
    let primes: Vec<i64> = args[5..].iter().map(|a| a.parse().unwrap()).collect();
    assert!(primes.len() <= 4 && stored_length <= 16 && extra <= 3, "at most 4 primes, 16 stored letters, 3 extra levels");
    let t = tables();

    let first = start(&t);
    let mut seen: Keys = Keys::with_capacity_and_hasher(reserve, Default::default());
    seen.insert(orbit_hash(&t, &first, 0, 1));
    // For each prime: vector modulo the prime -> the first word that gave it.
    let mut by_prime: Vec<Words> = primes.iter().map(|_| Words::with_capacity_and_hasher(reserve, Default::default())).collect();
    for (k, &p) in primes.iter().enumerate() {
        by_prime[k].insert(orbit_hash(&t, &first, p, 3), stored(0, 0));
    }
    let mut hits = vec![0u64; primes.len()];
    let mut dropped = 0u64;
    let mut frontier: Vec<u64> = vec![0];

    for length in 1..=stored_length {
        let only_compare = false;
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
                                let first_letter = if length > 1 { LETTERS[(word % 10) as usize] } else { 0 };
                                for (code, &letter) in LETTERS.iter().enumerate() {
                                    // Undoing the first letter leads back to a shorter word.
                                    if letter == -first_letter {
                                        continue;
                                    }
                                    let child = apply(t, &parent, letter);
                                    let exact_images = image_hashes(t, &child, 0, 1);
                                    let exact = exact_images.into_iter().min().unwrap();
                                    // The tables do not change while the workers run, so a
                                    // vector already stored can be dropped here.
                                    if seen.contains(&exact) {
                                        continue;
                                    }
                                    let mut reduced = [0u64; 4];
                                    let mut own_image = [0u8; 4];
                                    let mut wanted = !only_compare;
                                    for (k, &p) in primes.iter().enumerate() {
                                        let images = image_hashes(t, &child, p, 3);
                                        reduced[k] = images.into_iter().min().unwrap();
                                        wanted |= by_prime[k].contains_key(&reduced[k]);
                                        // A vector can agree with its own image modulo the
                                        // prime; the tables cannot see this, because both
                                        // belong to the same stored class.
                                        for g in 1..4 {
                                            if images[g] == images[0] && exact_images[g] != exact_images[0] {
                                                own_image[k] = g as u8;
                                                wanted = true;
                                            }
                                        }
                                    }
                                    // On the level that is only compared, a vector matters
                                    // only if it agrees with a stored one modulo some prime.
                                    if wanted {
                                        out.push(Candidate { exact, reduced, word: word * 10 + code as u64, own_image });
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
                    if candidate.own_image[k] != 0 {
                        let g = candidate.own_image[k] as usize;
                        let v = vector_of(&t, candidate.word, length);
                        if canonical(&image(&t, &v, g), p) == canonical(&v, p) && canonical(&image(&t, &v, g), 0) != canonical(&v, 0) {
                            hits[k] += 1;
                            if hits[k] <= 5000 {
                                let moved: Vec<String> = unpack(candidate.word, length).iter().map(|&l| image_letter(l, g).to_string()).collect();
                                println!("HIT {} {} | {}", p, show(candidate.word, length), moved.join(" "));
                            }
                        }
                    }
                    match by_prime[k].get(&candidate.reduced[k]) {
                        Some(&other) => {
                            // Compare the two vectors in full, so that a chance agreement of
                            // the 64-bit hash values is not reported.
                            let (other_word, other_length) = (other & ((1 << 58) - 1), (other >> 58) as usize);
                            let a = canonical(&vector_of(&t, candidate.word, length), p);
                            let partner = vector_of(&t, other_word, other_length);
                            // Find the symmetry that makes the stored vector agree.
                            if let Some(g) = (0..4).find(|&g| canonical(&image(&t, &partner, g), p) == a) {
                                hits[k] += 1;
                                if hits[k] <= 5000 {
                                    let moved: Vec<String> = unpack(other_word, other_length).iter().map(|&l| image_letter(l, g).to_string()).collect();
                                    println!("HIT {} {} | {}", p, show(candidate.word, length), moved.join(" "));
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
    if extra == 0 {
        return;
    }

    // The extra letters: each worker takes pieces of the list of stored words of full length
    // and tries every way of adding up to EXTRA letters.
    let next_piece = std::sync::atomic::AtomicUsize::new(0);
    let totals = std::sync::Mutex::new((vec![0u64; extra], vec![0u64; primes.len()]));
    const PIECE: usize = 20_000;
    let pieces = (frontier.len() + PIECE - 1) / PIECE;
    std::thread::scope(|scope| {
        for _ in 0..workers {
            let (t, primes, seen, by_prime, frontier, next_piece, totals) = (&t, &primes, &seen, &by_prime, &frontier, &next_piece, &totals);
            scope.spawn(move || loop {
                let piece = next_piece.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if piece >= pieces {
                    break;
                }
                let mut deep = Deep { t, primes, seen, by_prime, tried: vec![0; extra], hits: vec![0; primes.len()], lines: Vec::new() };
                for &word in &frontier[piece * PIECE..((piece + 1) * PIECE).min(frontier.len())] {
                    let parent = vector_of(t, word, stored_length);
                    deep.explore(&parent, word, stored_length, extra);
                }
                let mut total = totals.lock().unwrap();
                for line in &deep.lines {
                    println!("{}", line);
                }
                for k in 0..extra {
                    total.0[k] += deep.tried[k];
                }
                for k in 0..primes.len() {
                    total.1[k] += deep.hits[k];
                }
                if piece % 200 == 0 {
                    eprintln!("extra letters: piece {} of {} done; words tried per level {:?}; hits {:?}", piece, pieces, total.0, total.1);
                }
            });
        }
    });
    let total = totals.lock().unwrap();
    let hit_text: Vec<String> = primes.iter().zip(&total.1).map(|(p, h)| format!("{} modulo {}", h, p)).collect();
    for k in 0..extra {
        println!("length {} (compared only, not stored): {} words tried", stored_length + 1 + k, total.0[k]);
    }
    println!("hits among the compared-only words: {}", hit_text.join(", "));
}

/// What a worker needs for the extra letters, and what it collects.
struct Deep<'a> {
    t: &'a Tables,
    primes: &'a Vec<i64>,
    seen: &'a Keys,
    by_prime: &'a Vec<Words>,
    tried: Vec<u64>,
    hits: Vec<u64>,
    lines: Vec<String>,
}

impl Deep<'_> {
    /// Try every letter on top of `parent` (the vector of `word`, which has `length`
    /// letters), and go on for `left` letters in all.
    fn explore(&mut self, parent: &Vector, word: u64, length: usize, left: usize) {
        let t = self.t;
        let first_letter = if length > 0 { LETTERS[(word % 10) as usize] } else { 0 };
        let level = self.tried.len() - left;
        for (code, &letter) in LETTERS.iter().enumerate() {
            if letter == -first_letter {
                continue;
            }
            let child = apply(t, parent, letter);
            let child_word = word * 10 + code as u64;
            self.tried[level] += 1;
            // The hash over the integers is needed for every word that will get further
            // letters, and otherwise only when something agrees modulo a prime.
            let mut exact: Option<[u64; 4]> = None;
            if left > 1 {
                let images = image_hashes(t, &child, 0, 1);
                if self.seen.contains(&images.into_iter().min().unwrap()) {
                    continue;
                }
                exact = Some(images);
            }
            let mut is_stored = false;
            for k in 0..self.primes.len() {
                let p = self.primes[k];
                let images = image_hashes(t, &child, p, 3);
                let other = self.by_prime[k].get(&images.into_iter().min().unwrap()).copied();
                let own = (1..4).any(|g| images[g] == images[0]);
                if other.is_none() && !own {
                    continue;
                }
                let exact_images = *exact.get_or_insert_with(|| image_hashes(t, &child, 0, 1));
                if self.seen.contains(&exact_images.into_iter().min().unwrap()) {
                    // The same vector as a stored one, reached by a longer word.
                    is_stored = true;
                    break;
                }
                // Compare in full before reporting.
                let a = canonical(&child, p);
                let a_exact = canonical(&child, 0);
                let mut partner_text: Option<String> = None;
                if own {
                    for g in 1..4 {
                        let turned = image(t, &child, g);
                        if canonical(&turned, p) == a && canonical(&turned, 0) != a_exact {
                            let moved: Vec<String> = unpack(child_word, length + 1).iter().map(|&l| image_letter(l, g).to_string()).collect();
                            partner_text = Some(moved.join(" "));
                            break;
                        }
                    }
                }
                if partner_text.is_none() {
                    if let Some(other) = other {
                        let (other_word, other_length) = (other & ((1 << 58) - 1), (other >> 58) as usize);
                        let partner = vector_of(t, other_word, other_length);
                        for g in 0..4 {
                            let turned = image(t, &partner, g);
                            if canonical(&turned, p) == a && canonical(&turned, 0) != a_exact {
                                let moved: Vec<String> = unpack(other_word, other_length).iter().map(|&l| image_letter(l, g).to_string()).collect();
                                partner_text = Some(moved.join(" "));
                                break;
                            }
                        }
                    }
                }
                if let Some(text) = partner_text {
                    self.hits[k] += 1;
                    if self.lines.len() < 200 {
                        self.lines.push(format!("HIT {} {} | {}", p, show(child_word, length + 1), text));
                    }
                }
            }
            if left > 1 && !is_stored {
                self.explore(&child, child_word, length + 1, left - 1);
            }
        }
    }
}
