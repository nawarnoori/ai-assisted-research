// Paper A uses this for test (e), the search through the Burau representation (none of this is part of a proof). How to run it: see README.md of the paper folder.
//! Search for 4-strand braids whose reduced Burau matrix modulo a prime p has finite order
//! up to a power of t.
//!
//!     burau-order WORKERS P MAX_LENGTH
//!     burau-order WORKERS P LENGTH rotations
//!     burau-order selftest
//!
//! With the word `rotations` the program tests words of exactly LENGTH letters and only
//! one word out of each class of words that are rotations of one another (rotating a
//! word gives a conjugate braid, which has the same property). This costs about LENGTH
//! times less than the plain walk, so it reaches about two letters further.
//!
//! Why: the braid group has no elements of finite order except through its centre, so a
//! braid b whose matrix M satisfies M^n = t^k * identity modulo p, while b^n is not a
//! power of the full twist, gives a non-trivial braid in the kernel of the Burau
//! representation modulo p. For p = 7 no such kernel element is known. (Target proposed
//! in ideas/05c-cooper-long-for-7.md.)
//!
//! Test used: if M^n = t^k * identity then every eigenvalue of M is a root of unity times
//! t^(k/n). So the trace of M is 0 or c * t^(e/3), and the sum of the principal 2 x 2
//! minors is 0 or c' * t^(2e/3), where e is the exponent sum of the braid (the determinant
//! is (-t)^e) and c, c' are numbers modulo p. This is necessary, and it is sufficient
//! when 3 divides e, because then M / t^(e/3) has a characteristic polynomial with
//! constant coefficients and such a matrix has finite order in characteristic p.
//!
//! The program walks through every word of length at most MAX_LENGTH in the letters
//! a, b, c (the generators) and A, B, C (their inverses) that has no letter next to its
//! inverse and never has a or A directly after c or C (a and c commute, so one order is
//! enough). A word is tested only if its last letter is not the inverse of its first.
//! Many words pass for a harmless reason: the braid really is a root of a power of the
//! full twist (or is the trivial braid), and then it passes modulo every prime. To leave
//! these out, a word that passes modulo P is tested again modulo 127 and printed only if
//! it FAILS there. Every printed word is therefore a braid that is not such a root, with
//! a matrix of finite order up to a power of t modulo P: a suitable power of it, divided
//! by a power of the full twist, is a non-trivial element of the kernel modulo P.
//! Output lines: `word,exponent sum,trace,sum of minors,scalar or not`, polynomials written
//! as power:coefficient pairs. The numbers of words tested, passed and printed go to the
//! standard error.

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;

const SIZE: usize = 64;
const ZERO_AT: usize = 32;

/// A Laurent polynomial in t modulo p: coefficient of t^k at index k + ZERO_AT.
type Poly = [u8; SIZE];
/// A 3 x 3 matrix, stored by columns: m[column][row].
type Matrix = [[Poly; 3]; 3];

fn identity() -> Matrix {
    let mut m = [[[0u8; SIZE]; 3]; 3];
    for i in 0..3 {
        m[i][i][ZERO_AT] = 1;
    }
    m
}

/// column = x + factor * t^shift * y for all three rows, coefficients modulo p.
#[inline(always)]
fn combine(x: &[Poly; 3], keep: bool, y: &[Poly; 3], shift: i32, negative: bool, p: u8) -> [Poly; 3] {
    let mut out = [[0u8; SIZE]; 3];
    for r in 0..3 {
        for k in 1..SIZE - 1 {
            let source = (k as i32 - shift) as usize;
            let v = y[r][source];
            let v = if negative && v != 0 { p - v } else { v };
            let base = if keep { x[r][k] } else { 0 };
            let s = base + v;
            out[r][k] = if s >= p { s - p } else { s };
        }
    }
    out
}

/// The matrix M times the matrix of one letter (0 a, 1 A, 2 b, 3 B, 4 c, 5 C).
/// The generator matrices are the reduced Burau matrices
/// a: rows (-t, 1, 0), (0, 1, 0), (0, 0, 1);  b: rows (1, 0, 0), (t, -t, 1), (0, 0, 1);
/// c: rows (1, 0, 0), (0, 1, 0), (0, t, -t).
#[inline(always)]
fn times_letter(m: &Matrix, letter: usize, p: u8) -> Matrix {
    let mut out = *m;
    match letter {
        0 => {
            out[0] = combine(&m[0], false, &m[0], 1, true, p);
            out[1] = combine(&m[1], true, &m[0], 0, false, p);
        }
        1 => {
            out[0] = combine(&m[0], false, &m[0], -1, true, p);
            out[1] = combine(&m[1], true, &m[0], -1, false, p);
        }
        2 => {
            out[0] = combine(&m[0], true, &m[1], 1, false, p);
            out[1] = combine(&m[1], false, &m[1], 1, true, p);
            out[2] = combine(&m[2], true, &m[1], 0, false, p);
        }
        3 => {
            out[0] = combine(&m[0], true, &m[1], 0, false, p);
            out[1] = combine(&m[1], false, &m[1], -1, true, p);
            out[2] = combine(&m[2], true, &m[1], -1, false, p);
        }
        4 => {
            out[1] = combine(&m[1], true, &m[2], 1, false, p);
            out[2] = combine(&m[2], false, &m[2], 1, true, p);
        }
        _ => {
            out[1] = combine(&m[1], true, &m[2], 0, false, p);
            out[2] = combine(&m[2], false, &m[2], -1, true, p);
        }
    }
    out
}

/// True if the polynomial is 0 or a single term at the given power.
#[inline(always)]
fn zero_or_term_at(x: &[u16; 2 * SIZE], power: Option<i32>, zero_at: usize, p: u16) -> bool {
    let mut seen = None;
    for (k, &v) in x.iter().enumerate() {
        if v % p != 0 {
            if seen.is_some() {
                return false;
            }
            seen = Some(k as i32 - zero_at as i32);
        }
    }
    match seen {
        None => true,
        Some(k) => power == Some(k),
    }
}

fn show(x: &[u16], zero_at: usize, p: u16) -> String {
    let terms: Vec<String> = x.iter().enumerate().filter(|(_, &v)| v % p != 0).map(|(k, &v)| format!("{}:{}", k as i32 - zero_at as i32, v % p)).collect();
    if terms.is_empty() {
        "0".to_string()
    } else {
        terms.join(" ")
    }
}

/// Tests one matrix; returns the output fields after the word if it passes.
fn test(m: &Matrix, exponent_sum: i32, p: u8) -> Option<String> {
    let p16 = p as u16;
    // Trace: 0 or a single term at t^(e/3).
    let mut trace = [0u16; 2 * SIZE];
    for k in 0..SIZE {
        trace[k] = m[0][0][k] as u16 + m[1][1][k] as u16 + m[2][2][k] as u16;
    }
    let third = if exponent_sum % 3 == 0 { Some(exponent_sum / 3) } else { None };
    if !zero_or_term_at(&trace, third, ZERO_AT, p16) {
        return None;
    }
    // Sum of the principal 2 x 2 minors: 0 or a single term at t^(2e/3).
    let mut minors = [0i32; 2 * SIZE];
    let mut add_product = |x: &Poly, y: &Poly, sign: i32| {
        for (i, &xv) in x.iter().enumerate() {
            if xv != 0 {
                for (j, &yv) in y.iter().enumerate() {
                    if yv != 0 {
                        minors[i + j] += sign * (xv as i32) * (yv as i32);
                    }
                }
            }
        }
    };
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        add_product(&m[i][i], &m[j][j], 1);
        add_product(&m[j][i], &m[i][j], -1);
    }
    let mut reduced = [0u16; 2 * SIZE];
    for k in 0..2 * SIZE {
        reduced[k] = minors[k].rem_euclid(p as i32) as u16;
    }
    let two_thirds = third.map(|v| 2 * v);
    if !zero_or_term_at(&reduced, two_thirds, 2 * ZERO_AT, p16) {
        return None;
    }
    let mut scalar = true;
    for c in 0..3 {
        for r in 0..3 {
            if c != r && m[c][r].iter().any(|&v| v != 0) {
                scalar = false;
            }
        }
    }
    if m[0][0] != m[1][1] || m[0][0] != m[2][2] {
        scalar = false;
    }
    Some(format!("{},{},{},{}", exponent_sum, show(&trace, ZERO_AT, p16), show(&reduced, 2 * ZERO_AT, p16), if scalar { "scalar" } else { "not scalar" }))
}

const LETTERS: [char; 6] = ['a', 'A', 'b', 'B', 'c', 'C'];
const SIGN: [i32; 6] = [1, -1, 1, -1, 1, -1];

/// May `next` follow `last` in a word? Not its inverse, and not a or A after c or C.
#[inline(always)]
fn allowed(last: usize, next: usize) -> bool {
    !(last ^ 1 == next) && !(last >= 4 && next <= 1)
}

/// The prime used to recognise words that pass for every prime.
const REFERENCE_PRIME: u8 = 127;

/// Prints the word unless it also passes modulo the reference prime.
fn report(word: &[usize], exponent_sum: i32, fields: &str, passed: &mut u64, out: &Mutex<()>) {
    *passed += 1;
    let reference = word.iter().fold(identity(), |m, &l| times_letter(&m, l, REFERENCE_PRIME));
    if test(&reference, exponent_sum, REFERENCE_PRIME).is_none() {
        let text: String = word.iter().map(|&l| LETTERS[l]).collect();
        let _guard = out.lock().unwrap();
        println!("{},{}", text, fields);
    }
}

fn descend(word: &mut Vec<usize>, m: &Matrix, exponent_sum: i32, max_length: usize, p: u8, tested: &mut u64, passed: &mut u64, out: &Mutex<()>) {
    let last = *word.last().unwrap();
    if word[0] ^ 1 != last || word.len() == 1 {
        *tested += 1;
        if let Some(fields) = test(m, exponent_sum, p) {
            report(word, exponent_sum, &fields, passed, out);
        }
    }
    if word.len() == max_length {
        return;
    }
    for next in 0..6 {
        if allowed(last, next) {
            let product = times_letter(m, next, p);
            word.push(next);
            descend(word, &product, exponent_sum + SIGN[next], max_length, p, tested, passed, out);
            word.pop();
        }
    }
}

/// State of the walk through one word per rotation class. The words listed are the
/// "Lyndon words": words that come strictly first in the dictionary among their own
/// rotations (a word that is a repeated shorter word is left out, because the shorter
/// word is tested at its own length). The method is the standard one for listing
/// necklaces: letter t may not be smaller than letter t - period.
struct Rotations { length: usize, p: u8 }

impl Rotations {
    /// `word` holds letters 1..t-1 (index 0 is a fixed 0), `period` is the length of the
    /// shortest prefix that the word so far repeats, `m` is the matrix of the word so far.
    fn walk(&self, word: &mut Vec<usize>, period: usize, m: &Matrix, exponent_sum: i32, tested: &mut u64, passed: &mut u64, out: &Mutex<()>) {
        let t = word.len();
        if t > self.length {
            // A complete word: keep it only if it is not a repeated shorter word and if
            // the last letter may be followed by the first (the word is read in a circle).
            if period == self.length && allowed(word[self.length], word[1]) {
                *tested += 1;
                if let Some(fields) = test(m, exponent_sum, self.p) {
                    report(&word[1..], exponent_sum, &fields, passed, out);
                }
            }
            return;
        }
        for letter in word[t - period]..6 {
            if t >= 2 && !allowed(word[t - 1], letter) {
                continue;
            }
            let product = times_letter(m, letter, self.p);
            let next_period = if letter == word[t - period] { period } else { t };
            word.push(letter);
            self.walk(word, next_period, &product, exponent_sum + SIGN[letter], tested, passed, out);
            word.pop();
        }
    }

    /// All states of the walk with `depth` letters chosen, as (word, period).
    fn states(&self, depth: usize) -> Vec<(Vec<usize>, usize)> {
        fn go(r: &Rotations, word: &mut Vec<usize>, period: usize, depth: usize, out: &mut Vec<(Vec<usize>, usize)>) {
            let t = word.len();
            if t > depth {
                out.push((word.clone(), period));
                return;
            }
            for letter in word[t - period]..6 {
                if t >= 2 && !allowed(word[t - 1], letter) {
                    continue;
                }
                let next_period = if letter == word[t - period] { period } else { t };
                word.push(letter);
                go(r, word, next_period, depth, out);
                word.pop();
            }
        }
        let mut out = Vec::new();
        go(self, &mut vec![0], 1, depth, &mut out);
        out
    }
}

fn run_rotations(workers: usize, p: u8, length: usize) {
    let search = Rotations { length, p };
    let states = search.states(5.min(length));
    let out = Mutex::new(());
    let next = AtomicUsize::new(0);
    let tested_all = AtomicU64::new(0);
    let passed_all = AtomicU64::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let (mut tested, mut passed) = (0u64, 0u64);
                loop {
                    let job = next.fetch_add(1, Ordering::Relaxed);
                    if job >= states.len() {
                        break;
                    }
                    let (mut word, period) = states[job].clone();
                    let m = word[1..].iter().fold(identity(), |m, &l| times_letter(&m, l, p));
                    let e: i32 = word[1..].iter().map(|&l| SIGN[l]).sum();
                    search.walk(&mut word, period, &m, e, &mut tested, &mut passed, &out);
                }
                tested_all.fetch_add(tested, Ordering::Relaxed);
                passed_all.fetch_add(passed, Ordering::Relaxed);
            });
        }
    });
    eprintln!("p = {}, one word per rotation class, exactly {} letters: {} words tested, {} passed modulo p", p, length, tested_all.load(Ordering::Relaxed), passed_all.load(Ordering::Relaxed));
}

fn selftest() {
    for p in [2u8, 3, 5, 7] {
        let word = |letters: &[usize]| letters.iter().fold(identity(), |m, &l| times_letter(&m, l, p));
        assert!(word(&[0, 1]) == identity() && word(&[2, 3]) == identity() && word(&[4, 5]) == identity() && word(&[1, 0]) == identity() && word(&[3, 2]) == identity() && word(&[5, 4]) == identity());
        assert!(word(&[0, 2, 0]) == word(&[2, 0, 2]), "a b a = b a b");
        assert!(word(&[2, 4, 2]) == word(&[4, 2, 4]), "b c b = c b c");
        assert!(word(&[0, 4]) == word(&[4, 0]), "a c = c a");
        // The full twist (a b c)^4 is the scalar t^4, so a b c must pass the test.
        let x = word(&[0, 2, 4]);
        assert!(test(&x, 3, p).is_some(), "a b c passes");
        let full = word(&[0, 2, 4, 0, 2, 4, 0, 2, 4, 0, 2, 4]);
        assert!(test(&full, 12, p).unwrap().ends_with(",scalar"), "full twist is a scalar");
        assert!(test(&word(&[0]), 1, p).is_none(), "a generator does not pass");
    }
    println!("selftest passed");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "selftest" {
        selftest();
        return;
    }
    if args.len() == 5 && args[4] == "rotations" {
        let length: usize = args[3].parse().unwrap();
        assert!(length >= 2 && length <= 30, "LENGTH between 2 and 30");
        run_rotations(args[1].parse().unwrap(), args[2].parse().unwrap(), length);
        return;
    }
    if args.len() != 4 {
        eprintln!("usage: burau-order WORKERS P MAX_LENGTH [rotations]   |   burau-order selftest");
        std::process::exit(2);
    }
    let workers: usize = args[1].parse().unwrap();
    let p: u8 = args[2].parse().unwrap();
    let max_length: usize = args[3].parse().unwrap();
    assert!(max_length <= 30 && p >= 2 && p <= 113, "MAX_LENGTH at most 30, P at most 113");

    // Jobs: every allowed word of length 4 (or the full length if that is shorter).
    let prefix_length = 4.min(max_length);
    let mut prefixes: Vec<Vec<usize>> = (0..6).map(|l| vec![l]).collect();
    let mut short: Vec<Vec<usize>> = prefixes.clone();
    for _ in 1..prefix_length {
        let mut longer = Vec::new();
        for w in &prefixes {
            for next in 0..6 {
                if allowed(*w.last().unwrap(), next) {
                    let mut v = w.clone();
                    v.push(next);
                    longer.push(v);
                }
            }
        }
        short.extend(longer.iter().cloned());
        prefixes = longer;
    }
    let out = Mutex::new(());
    // Words shorter than the prefix length are tested here, once.
    let mut tested_short = 0u64;
    let mut passed_short = 0u64;
    for w in short.iter().filter(|w| w.len() < prefix_length) {
        let m = w.iter().fold(identity(), |m, &l| times_letter(&m, l, p));
        let e: i32 = w.iter().map(|&l| SIGN[l]).sum();
        if w[0] ^ 1 != *w.last().unwrap() || w.len() == 1 {
            tested_short += 1;
            if let Some(fields) = test(&m, e, p) {
                report(w, e, &fields, &mut passed_short, &out);
            }
        }
    }
    let next = AtomicUsize::new(0);
    let tested_all = AtomicU64::new(tested_short);
    let passed_all = AtomicU64::new(passed_short);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let (mut tested, mut passed) = (0u64, 0u64);
                loop {
                    let job = next.fetch_add(1, Ordering::Relaxed);
                    if job >= prefixes.len() {
                        break;
                    }
                    let mut word = prefixes[job].clone();
                    let m = word.iter().fold(identity(), |m, &l| times_letter(&m, l, p));
                    let e: i32 = word.iter().map(|&l| SIGN[l]).sum();
                    descend(&mut word, &m, e, max_length, p, &mut tested, &mut passed, &out);
                }
                tested_all.fetch_add(tested, Ordering::Relaxed);
                passed_all.fetch_add(passed, Ordering::Relaxed);
            });
        }
    });
    eprintln!("p = {}, words up to length {}: {} words tested, {} passed modulo p", p, max_length, tested_all.load(Ordering::Relaxed), passed_all.load(Ordering::Relaxed));
}
