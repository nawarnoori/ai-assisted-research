// Paper A uses this for closed 3-braids multiplied by full twists. How to run it: see README.md of the paper folder.
//! Looks for closed braids on three strands that are knots whose Jones polynomial is 1
//! modulo some m >= 2.
//!
//!     three-braids alternating LENGTH TWISTS THREADS
//!     three-braids all LENGTH TWISTS THREADS
//!     three-braids selftest
//!
//! For a braid b on three strands with exponent sum e whose closure is a knot (e is then
//! even), the Jones polynomial of the closure is t^(e/2) (t + 1/t + trace B(b)), where B is
//! the reduced Burau representation (2 x 2 matrices of Laurent polynomials).  The full
//! twist acts as the scalar t^3, so for the braid (full twist)^d w the polynomial is
//! t^(e/2) (t + 1/t + t^(3d) trace B(w)) with e = e(w) + 6d.
//!
//! Mode `alternating` walks through every word of the given length in the two letters
//! a = sigma_1 and B = inverse of sigma_2 (every 3-braid that is not one of a few special
//! families is conjugate to a full-twist power times such a word).  Mode `all` walks
//! through every reduced word in the four letters, which also covers the special families
//! for small lengths.  For each word whose closure is a knot and each d from -TWISTS to
//! TWISTS it prints a line when some m >= 2 divides every coefficient of V - 1:
//!     m,d,word,power:coefficient pairs of V
//! and a line `term,m,k,d,word,pairs of V` when V is the single power t^k modulo m with
//! k not 0 (by the theorem in ideas/03d-single-powers-of-t.md, 6m then divides k)
//! with m = 0 when V is exactly 1.

use std::thread;

const SIZE: usize = 96;
const OFFSET: i32 = 48;

#[derive(Clone, Copy)]
struct Poly {
    c: [i64; SIZE],
}

impl Poly {
    fn zero() -> Poly { Poly { c: [0; SIZE] } }
    fn term(power: i32, value: i64) -> Poly {
        let mut p = Poly::zero();
        p.c[(power + OFFSET) as usize] = value;
        p
    }
    /// self * value * t^shift + other
    fn shifted_plus(&self, shift: i32, value: i64, other: &Poly) -> Poly {
        let mut r = *other;
        for i in 0..SIZE {
            if self.c[i] != 0 {
                r.c[(i as i32 + shift) as usize] += value * self.c[i];
            }
        }
        r
    }
}

type Matrix = [[Poly; 2]; 2];

/// Multiplies m on the right by a generator.  Letters: 0 = sigma_1, 1 = inverse of
/// sigma_1, 2 = sigma_2, 3 = inverse of sigma_2.
/// sigma_1 = [[-t, 1], [0, 1]], its inverse = [[-1/t, 1/t], [0, 1]],
/// sigma_2 = [[1, 0], [t, -t]], its inverse = [[1, 0], [1, -1/t]].
fn times(m: &Matrix, letter: u8) -> Matrix {
    let z = Poly::zero();
    let mut r = [[z; 2]; 2];
    for row in 0..2 {
        let (a, b) = (&m[row][0], &m[row][1]);
        match letter {
            0 => { r[row][0] = a.shifted_plus(1, -1, &z); r[row][1] = a.shifted_plus(0, 1, b); }
            1 => { r[row][0] = a.shifted_plus(-1, -1, &z); r[row][1] = a.shifted_plus(-1, 1, b); }
            2 => { r[row][0] = b.shifted_plus(1, 1, a); r[row][1] = b.shifted_plus(1, -1, &z); }
            _ => { r[row][0] = b.shifted_plus(0, 1, a); r[row][1] = b.shifted_plus(-1, -1, &z); }
        }
    }
    r
}

fn identity() -> Matrix {
    let z = Poly::zero();
    [[Poly::term(0, 1), z], [z, Poly::term(0, 1)]]
}

fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }

/// The permutation of the three strands, as an index into the six permutations.
fn permute(p: [u8; 3], letter: u8) -> [u8; 3] {
    let mut q = p;
    if letter < 2 { q.swap(0, 1) } else { q.swap(1, 2) }
    q
}

fn is_three_cycle(p: [u8; 3]) -> bool { p[0] != 0 && p[1] != 1 && p[2] != 2 }

/// For the braid (full twist)^d w: V - 1 = t^(3d+h) (trace + t^(1-3d) + t^(-1-3d) - t^(-3d-h))
/// with h = (e(w) + 6d) / 2.  Returns the powers and coefficients of the bracket on the
/// right, which has the same common divisor as V - 1, together with the shift 3d + h.
fn bracket_terms(trace: &Poly, exponent: i32, d: i32) -> Option<(Vec<(i32, i64)>, i32)> {
    let e = exponent + 6 * d;
    if e % 2 != 0 { return None; }
    let h = e / 2;
    let mut terms: Vec<(i32, i64)> = Vec::new();
    for i in 0..SIZE {
        if trace.c[i] != 0 { terms.push((i as i32 - OFFSET, trace.c[i])); }
    }
    for (power, value) in [(1 - 3 * d, 1i64), (-1 - 3 * d, 1), (-3 * d - h, -1)] {
        match terms.iter_mut().find(|t| t.0 == power) {
            Some(t) => t.1 += value,
            None => terms.push((power, value)),
        }
    }
    terms.retain(|t| t.1 != 0);
    terms.sort();
    Some((terms, 3 * d + h))
}

/// Looks for V = t^k modulo some m >= 2 with k not 0, for the braid (full twist)^d w.
/// Here V = t^h (t + 1/t + t^(3d) trace) with h = (e(w) + 6d) / 2, so the test is that
/// all coefficients of the bracket except one are divisible by m and that one is 1
/// modulo m. A hit is the line `term,m,k,d,word,power:coefficient pairs of V`.
/// Such a knot joined with its mirror image would be a knot with V = 1 modulo m.
fn single_term(word: &[u8], trace: &Poly, exponent: i32, d: i32, out: &mut Vec<String>) {
    let e = exponent + 6 * d;
    if e % 2 != 0 { return; }
    let h = e / 2;
    let mut terms: Vec<(i32, i64)> = Vec::new();
    for i in 0..SIZE {
        if trace.c[i] != 0 { terms.push((i as i32 - OFFSET + 3 * d, trace.c[i])); }
    }
    for power in [1, -1] {
        match terms.iter_mut().find(|t| t.0 == power) {
            Some(t) => t.1 += 1,
            None => terms.push((power, 1)),
        }
    }
    terms.retain(|t| t.1 != 0);
    terms.sort();
    let n = terms.len();
    if n < 2 { return; }
    // before[i] is the common divisor of the coefficients before place i, after[i] of
    // those from place i on; so the divisor of all but place i is gcd(before[i], after[i+1]).
    let mut before = vec![0i64; n + 1];
    let mut after = vec![0i64; n + 1];
    for i in 0..n { before[i + 1] = gcd(before[i], terms[i].1); }
    for i in (0..n).rev() { after[i] = gcd(after[i + 1], terms[i].1); }
    for i in 0..n {
        let m = gcd(gcd(before[i], after[i + 1]), terms[i].1 - 1);
        let k = terms[i].0 + h;
        if m >= 2 && k != 0 {
            let text: Vec<String> = terms.iter().map(|t| format!("{}:{}", t.0 + h, t.1)).collect();
            let letters: String = word.iter().map(|&l| ['a', 'A', 'b', 'B'][l as usize]).collect();
            out.push(format!("term,{},{},{},{},{}", m, k, d, letters, text.join(" ")));
        }
    }
}

fn report(word: &[u8], trace: &Poly, exponent: i32, twists: i32, out: &mut Vec<String>) {
    // A cheap necessary condition: away from at most three powers every coefficient of
    // the trace is divisible by m, so at most three coefficients can be 1 or -1.
    let units = trace.c.iter().filter(|&&x| x == 1 || x == -1).count();
    if units > 3 { return; }
    for d in -twists..=twists {
        single_term(word, trace, exponent, d, out);
        let (terms, shift) = match bracket_terms(trace, exponent, d) { Some(x) => x, None => continue };
        let g = terms.iter().fold(0, |g, t| gcd(g, t.1));
        if g == 1 { continue; }
        // Write out V itself: shift the bracket and add the constant 1.
        let mut v: Vec<(i32, i64)> = terms.iter().map(|t| (t.0 + shift, t.1)).collect();
        match v.iter_mut().find(|t| t.0 == 0) { Some(t) => t.1 += 1, None => v.push((0, 1)) }
        v.retain(|t| t.1 != 0);
        v.sort();
        let text: Vec<String> = v.iter().map(|t| format!("{}:{}", t.0, t.1)).collect();
        let letters: String = word.iter().map(|&l| ['a', 'A', 'b', 'B'][l as usize]).collect();
        out.push(format!("{},{},{},{}", g, d, letters, text.join(" ")));
    }
}

struct Walk { length: usize, twists: i32, letters: Vec<u8>, reduced: bool }

fn walk(w: &Walk, word: &mut Vec<u8>, m: &Matrix, p: [u8; 3], exponent: i32, out: &mut Vec<String>, counts: &mut [u64; 2]) {
    if word.len() == w.length {
        counts[0] += 1;
        if is_three_cycle(p) {
            counts[1] += 1;
            let mut trace = m[0][0];
            for i in 0..SIZE { trace.c[i] += m[1][1].c[i]; }
            report(word, &trace, exponent, w.twists, out);
        }
        return;
    }
    for &letter in &w.letters {
        if w.reduced {
            if let Some(&last) = word.last() { if last == (letter ^ 1) { continue; } }
        }
        word.push(letter);
        let next = times(m, letter);
        walk(w, word, &next, permute(p, letter), exponent + if letter % 2 == 0 { 1 } else { -1 }, out, counts);
        word.pop();
    }
}

fn jones_of(word: &[u8], d: i32) -> Vec<(i32, i64)> {
    let mut m = identity();
    let mut exponent = 0;
    for &l in word { m = times(&m, l); exponent += if l % 2 == 0 { 1 } else { -1 }; }
    let mut trace = m[0][0];
    for i in 0..SIZE { trace.c[i] += m[1][1].c[i]; }
    let (terms, shift) = bracket_terms(&trace, exponent, d).unwrap();
    let mut v: Vec<(i32, i64)> = terms.iter().map(|t| (t.0 + shift, t.1)).collect();
    match v.iter_mut().find(|t| t.0 == 0) { Some(t) => t.1 += 1, None => v.push((0, 1)) }
    v.retain(|t| t.1 != 0);
    v.sort();
    v
}

fn selftest() {
    // The closure of (a B)^2 is the figure-eight knot: V = t^-2 - t^-1 + 1 - t + t^2.
    assert_eq!(jones_of(&[0, 3, 0, 3], 0), vec![(-2, 1), (-1, -1), (0, 1), (1, -1), (2, 1)]);
    // The closure of a b is the unknot.
    assert_eq!(jones_of(&[0, 2], 0), vec![(0, 1)]);
    // The closure of a a a b is a trefoil: V = t + t^3 - t^4.
    assert_eq!(jones_of(&[0, 0, 0, 2], 0), vec![(1, 1), (3, 1), (4, -1)]);
    // The same knot written with one full twist taken out: (a b)^3 = full twist, and
    // a a a b = (full twist) w needs w = (a b)^-3 a a a b; here simply check that the full
    // twist is the scalar t^3.
    let mut m = identity();
    for &l in &[0u8, 2, 0, 2, 0, 2] { m = times(&m, l); }
    assert_eq!(m[0][0].c[(3 + OFFSET) as usize], 1);
    assert!(m[0][1].c.iter().all(|&x| x == 0) && m[1][0].c.iter().all(|&x| x == 0));
    // The torus knot T(3,4) is the closure of (a b)^4 = (full twist) a b: V = t^3 + t^5 - t^8.
    assert_eq!(jones_of(&[0, 2], 1), vec![(3, 1), (5, 1), (8, -1)]);
    assert_eq!(jones_of(&[0, 2, 0, 2, 0, 2, 0, 2], 0), vec![(3, 1), (5, 1), (8, -1)]);
    println!("selftest passed");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "selftest" { selftest(); return; }
    let length: usize = args[2].parse().unwrap();
    let twists: i32 = args[3].parse().unwrap();
    let threads: usize = args[4].parse().unwrap();
    let (letters, reduced) = if args[1] == "alternating" { (vec![0u8, 3], false) } else { (vec![0u8, 1, 2, 3], true) };
    // Deal out the words by their first few letters.
    let prefix_length = 6.min(length);
    let mut prefixes: Vec<Vec<u8>> = vec![vec![]];
    for _ in 0..prefix_length {
        let mut next = Vec::new();
        for p in &prefixes {
            for &l in &letters {
                if reduced { if let Some(&last) = p.last() { if last == (l ^ 1) { continue; } } }
                let mut q = p.clone(); q.push(l); next.push(q);
            }
        }
        prefixes = next;
    }
    let mut handles = Vec::new();
    for t in 0..threads {
        let mine: Vec<Vec<u8>> = prefixes.iter().enumerate().filter(|(i, _)| i % threads == t).map(|(_, p)| p.clone()).collect();
        let letters = letters.clone();
        handles.push(thread::spawn(move || {
            let w = Walk { length, twists, letters, reduced };
            let mut out = Vec::new();
            let mut counts = [0u64; 2];
            for prefix in mine {
                let mut m = identity();
                let mut p = [0u8, 1, 2];
                let mut exponent = 0;
                for &l in &prefix { m = times(&m, l); p = permute(p, l); exponent += if l % 2 == 0 { 1 } else { -1 }; }
                let mut word = prefix.clone();
                walk(&w, &mut word, &m, p, exponent, &mut out, &mut counts);
            }
            (out, counts)
        }));
    }
    let mut total = [0u64; 2];
    for h in handles {
        let (out, counts) = h.join().unwrap();
        for line in out { println!("{}", line); }
        total[0] += counts[0]; total[1] += counts[1];
    }
    eprintln!("length {}: {} words, {} with a knot as closure", length, total[0], total[1]);
}
