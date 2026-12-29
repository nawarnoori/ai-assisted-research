// Paper A uses this for test (d), Montesinos knots. How to run it: see README.md of the paper folder.
//! Search Montesinos knots for Jones polynomial 1 modulo m, without any knot table.
//!
//!     montesinos-scan WORKERS TANGLES MAX_CROSSINGS MAX_SHIFT MODULUS_1 MODULUS_2
//!
//! A Montesinos knot is a ring of TANGLES rational tangles plus MAX_SHIFT or fewer extra
//! crossings (of either kind) between the first and the last tangle. The program goes
//! through every such ring with at most MAX_CROSSINGS crossings in all and prints the
//! knots whose Jones polynomial V has every coefficient of V - 1 divisible by MODULUS_1
//! or by MODULUS_2 (two different primes such as 5 and 7), and V is not 1.
//! The method and its formulas are in knot-tables/montesinos/montesinos_plan.py, which is
//! the slow reference version that this program was checked against.
//!
//! A rational tangle is given by its twists c1, c2, ..., an even number of entries, all
//! positive or all negative: c1 crossings added on the right, then c2 at the bottom, and
//! so on. Its bracket is a*[0] + b*[inf] with Laurent polynomials a and b in A.
//!
//! Speed: the bracket of a knot for m is a single power of A modulo m, so it is still a
//! single term after A^32 is replaced by 1. The powers of A in each of these polynomials
//! are all equal modulo 4, so 8 numbers modulo MODULUS_1 * MODULUS_2 hold such a "folded"
//! polynomial. The search works with these and computes the full polynomial only for the
//! few rings that pass the single-term test.
//!
//! Output lines: `m,crossings,shift,tangles,lowest power of t,coefficients of V`, where
//! tangles is like `2.1/-1.3/1.2` (the twists of each tangle). A summary goes to the
//! standard error. A knot with V equal to a single power t^k modulo m, k not 0, is also
//! printed, once per (m, k, crossings): `term,m,k,crossings,shift,tangles`. Rings that differ by turning the ring or by a mirror image are not all
//! removed, so one knot can be printed several times.

use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;

/// A Laurent polynomial in A: the lowest power and the coefficients from there upwards.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Poly {
    low: i32,
    c: Vec<i64>,
}

impl Poly {
    fn zero() -> Poly {
        Poly { low: 0, c: vec![] }
    }
    fn term(power: i32, coefficient: i64) -> Poly {
        Poly { low: power, c: vec![coefficient] }
    }
    /// Removes zero coefficients at both ends, so that equal polynomials compare equal.
    fn trimmed(mut self) -> Poly {
        while self.c.last() == Some(&0) {
            self.c.pop();
        }
        let lead = self.c.iter().take_while(|&&v| v == 0).count();
        if lead > 0 {
            self.c.drain(..lead);
            self.low += lead as i32;
        }
        if self.c.is_empty() {
            self.low = 0;
        }
        self
    }
    fn add(&self, other: &Poly) -> Poly {
        if self.c.is_empty() {
            return other.clone();
        }
        if other.c.is_empty() {
            return self.clone();
        }
        let low = self.low.min(other.low);
        let high = (self.low + self.c.len() as i32).max(other.low + other.c.len() as i32);
        let mut c = vec![0i64; (high - low) as usize];
        for (i, v) in self.c.iter().enumerate() {
            c[(self.low - low) as usize + i] += v;
        }
        for (i, v) in other.c.iter().enumerate() {
            c[(other.low - low) as usize + i] += v;
        }
        Poly { low, c }.trimmed()
    }
    fn mul(&self, other: &Poly) -> Poly {
        if self.c.is_empty() || other.c.is_empty() {
            return Poly::zero();
        }
        let mut c = vec![0i64; self.c.len() + other.c.len() - 1];
        for (i, x) in self.c.iter().enumerate() {
            if *x != 0 {
                for (j, y) in other.c.iter().enumerate() {
                    c[i + j] += x * y;
                }
            }
        }
        Poly { low: self.low + other.low, c }.trimmed()
    }
    /// The polynomial with A^32 replaced by 1 and coefficients reduced modulo `modulus`.
    /// `class_if_zero` is the class modulo 4 to give the zero polynomial.
    fn folded(&self, modulus: i64, class_if_zero: u32) -> Folded {
        if self.c.is_empty() {
            return Folded { class: class_if_zero, c: [0; 8] };
        }
        let class = self.low.rem_euclid(4);
        let mut r = [0i64; 8];
        for (i, v) in self.c.iter().enumerate() {
            let power = self.low + i as i32;
            assert!(*v == 0 || (power - class) % 4 == 0, "powers of A are not all equal modulo 4");
            if *v != 0 {
                let k = ((power - class) / 4).rem_euclid(8) as usize;
                r[k] = (r[k] + v).rem_euclid(modulus);
            }
        }
        let mut c = [0u32; 8];
        for k in 0..8 {
            c[k] = r[k] as u32;
        }
        Folded { class: class as u32, c }
    }
}

/// A polynomial with A^32 replaced by 1 whose powers of A are all equal to `class`
/// modulo 4: it stands for the sum of c[k] * A^(class + 4k).
#[derive(Clone, Copy)]
struct Folded {
    class: u32,
    c: [u32; 8],
}

/// d = -A^2 - A^-2, the value of a closed loop.
fn loop_value() -> Poly {
    Poly { low: -2, c: vec![-1, 0, 0, 0, -1] }
}

/// The pair (alpha, beta) of the tangle `s` followed on its right by the tangle `t`.
fn tangle_sum(s: &(Poly, Poly), t: &(Poly, Poly)) -> (Poly, Poly) {
    let alpha = s.0.mul(&t.0);
    let beta = s.0.mul(&t.1).add(&s.1.mul(&t.0)).add(&loop_value().mul(&s.1.mul(&t.1)));
    (alpha, beta)
}

/// The pair of a single crossing; `sign` is 1 or -1 for the two kinds of crossing.
fn crossing(sign: i32) -> (Poly, Poly) {
    (Poly::term(sign, 1), Poly::term(-sign, 1))
}

/// The pair of the rational tangle with the given twists (see the top of this file).
fn rational(twists: &[i32]) -> (Poly, Poly) {
    let mut t = (Poly::term(0, 1), Poly::zero());
    for (i, &count) in twists.iter().enumerate() {
        let sign = if count > 0 { 1 } else { -1 };
        for _ in 0..count.abs() {
            if i % 2 == 0 {
                t = tangle_sum(&t, &crossing(sign));
            } else {
                // A twist at the bottom is a twist on the right of the tangle turned by a
                // quarter turn, which swaps [0] and [inf] and the kind of crossing.
                let turned = (t.1.clone(), t.0.clone());
                let sum = tangle_sum(&turned, &crossing(-sign));
                t = (sum.1, sum.0);
            }
        }
    }
    t
}

/// The bracket of the closed ring: d * alpha + beta.
fn closure(t: &(Poly, Poly)) -> Poly {
    loop_value().mul(&t.0).add(&t.1)
}

/// The Jones polynomial (lowest power of t, coefficients) of a knot from its bracket, or
/// None when the bracket is not that of a knot. The unit between the bracket and V is
/// the only one that gives V(1) = 1 and V'(1) = 0.
fn jones(bracket: &Poly) -> Option<(i32, Vec<i64>)> {
    let sum: i64 = bracket.c.iter().sum();
    if sum.abs() != 1 {
        return None;
    }
    if bracket.c.iter().enumerate().any(|(i, &v)| v != 0 && i % 4 != 0) {
        return None;
    }
    // In t = A^-4 the highest power of A is the lowest power of t.
    let coefficients: Vec<i64> = bracket.c.iter().rev().step_by(4).map(|&v| sum * v).collect();
    let derivative: i64 = coefficients.iter().enumerate().map(|(i, &v)| i as i64 * v).sum();
    Some((-(derivative as i32), coefficients))
}

/// Product of two folded polynomials, coefficients modulo `modulus`.
#[inline(always)]
fn fold_mul(x: &Folded, y: &Folded, modulus: u32) -> Folded {
    let mut r = [0u32; 8];
    // If the two classes add up to 4 or more, everything moves up by one place.
    let class = x.class + y.class;
    let carry = (class >= 4) as usize;
    for i in 0..8 {
        let xi = x.c[i];
        for j in 0..8 {
            r[(i + j + carry) & 7] += xi * y.c[j];
        }
    }
    for v in r.iter_mut() {
        *v %= modulus;
    }
    Folded { class: class & 3, c: r }
}

#[inline(always)]
fn fold_add(x: &Folded, y: &Folded, modulus: u32) -> Folded {
    debug_assert!(x.class == y.class);
    let mut r = [0u32; 8];
    for i in 0..8 {
        r[i] = (x.c[i] + y.c[i]) % modulus;
    }
    Folded { class: x.class, c: r }
}

/// One rational tangle, with what the search needs from it. The full polynomials are not
/// kept: at about 2 kB per tangle they filled 32 GB for 16 million tangles. They are
/// computed again from the twists for the few rings that pass the quick test.
struct Tangle {
    twists: Box<[i8]>,
    crossings: i32,
    a: Folded,
    b: Folded,
    /// a + d * b, folded; used when a further tangle follows this one.
    a_plus_db: Folded,
}

impl Tangle {
    /// The two full polynomials of the tangle, computed from its twists.
    fn exact(&self) -> (Poly, Poly) {
        let twists: Vec<i32> = self.twists.iter().map(|&c| c as i32).collect();
        rational(&twists)
    }
}

/// Two independent 64-bit hash values of a pair of polynomials. The list of tangles keeps
/// one tangle per value; two different tangles with the same 128 bits would be merged by
/// mistake, which has a chance of about 10^-24 for 100 million tangles.
fn fingerprint(exact: &(Poly, Poly)) -> (u64, u64) {
    use std::hash::{Hash, Hasher};
    let mut first = std::collections::hash_map::DefaultHasher::new();
    exact.hash(&mut first);
    let mut second = std::collections::hash_map::DefaultHasher::new();
    0x9e3779b97f4a7c15u64.hash(&mut second);
    exact.1.hash(&mut second);
    exact.0.hash(&mut second);
    (first.finish(), second.finish())
}

/// All lists of positive whole numbers with the given sum and an even number of entries.
fn even_compositions(sum: i32) -> Vec<Vec<i32>> {
    fn extend(rest: i32, current: &mut Vec<i32>, out: &mut Vec<Vec<i32>>) {
        if rest == 0 {
            if current.len() % 2 == 0 {
                out.push(current.clone());
            }
            return;
        }
        for first in 1..=rest {
            current.push(first);
            extend(rest - first, current, out);
            current.pop();
        }
    }
    let mut out = Vec::new();
    extend(sum, &mut Vec::new(), &mut out);
    out
}

struct Search {
    tangles: Vec<Tangle>,
    /// first_with[c] is the index of the first tangle with more than c crossings.
    first_with: Vec<usize>,
    count: usize,
    max_crossings: i32,
    moduli: [u32; 2],
    product: u32,
    d: Folded,
    /// True when the quick test is switched off for testing.
    no_quick: bool,
}

impl Search {
    /// Goes through the rings that start with the tangles in `chosen` and reports hits.
    fn descend(&self, chosen: &mut Vec<usize>, alpha: &Folded, beta: &Folded, used: i32, shift: i32, tested: &mut u64, passed: &mut u64, hits: &Mutex<HashSet<String>>) {
        let left = self.max_crossings - used;
        let first = chosen[0];
        if chosen.len() + 1 == self.count {
            // Last tangle: bracket = a * (d alpha + beta) + b * (alpha + d beta).
            let x = fold_add(&fold_mul(&self.d, alpha, self.product), beta, self.product);
            let y = fold_add(alpha, &fold_mul(&self.d, beta, self.product), self.product);
            let end = self.first_with[left.max(0) as usize];
            // The two products can differ by one place, depending on the classes; y is
            // kept moved down by one place, as it is, and moved up by one place.
            let mut y_moved = [[0u32; 8]; 3];
            for k in 0..8 {
                y_moved[0][k] = y.c[(k + 1) & 7];
                y_moved[1][k] = y.c[k];
                y_moved[2][k] = y.c[(k + 7) & 7];
            }
            for index in first..end {
                let t = &self.tangles[index];
                let places = (t.b.class + y.class + 4 - t.a.class - x.class) / 4;
                debug_assert!((t.b.class + y.class + 4 - t.a.class - x.class) % 4 == 0 && places <= 2);
                let ys = &y_moved[places as usize];
                let mut r = [0u32; 8];
                for i in 0..8 {
                    let (ai, bi) = (t.a.c[i], t.b.c[i]);
                    for j in 0..8 {
                        r[(i + j) & 7] += ai * x.c[j] + bi * ys[j];
                    }
                }
                *tested += 1;
                let single = |m: u32| r.iter().filter(|&&v| v % m != 0).count() == 1;
                // With the environment variable MONTESINOS_NO_QUICK set, every ring gets
                // the full computation. This is slow and exists only to test the quick test.
                if self.no_quick || single(self.moduli[0]) || single(self.moduli[1]) {
                    *passed += 1;
                    chosen.push(index);
                    self.check_exactly(chosen, shift, hits);
                    chosen.pop();
                }
            }
            return;
        }
        // Each further tangle needs at least 2 crossings.
        let reserve = 2 * (self.count - chosen.len() - 1) as i32;
        let end = self.first_with[(left - reserve).max(0) as usize];
        for index in first..end {
            let t = &self.tangles[index];
            let new_alpha = fold_mul(alpha, &t.a, self.product);
            let new_beta = fold_add(&fold_mul(alpha, &t.b, self.product), &fold_mul(beta, &t.a_plus_db, self.product), self.product);
            chosen.push(index);
            self.descend(chosen, &new_alpha, &new_beta, used + t.crossings, shift, tested, passed, hits);
            chosen.pop();
        }
    }

    /// Computes the full Jones polynomial of one ring and records it if it is a knot for
    /// one of the two moduli.
    fn check_exactly(&self, chosen: &[usize], shift: i32, hits: &Mutex<HashSet<String>>) {
        let mut sum = rational(&[shift]);
        let mut crossings = shift.abs();
        for &index in chosen {
            sum = tangle_sum(&sum, &self.tangles[index].exact());
            crossings += self.tangles[index].crossings;
        }
        let (low, coefficients) = match jones(&closure(&sum)) {
            Some(v) => v,
            None => return,
        };
        // Single powers of t: V = t^k modulo m with k not 0. These lines start with
        // `term`, and the hit lines for V = 1 modulo m start with m as before.
        for &m in &self.moduli {
            let mut others = coefficients.iter().enumerate().filter(|(_, &v)| v % m as i64 != 0);
            if let (Some((at, &value)), None) = (others.next(), others.next()) {
                let power = low + at as i32;
                if power != 0 && (value - 1) % m as i64 == 0 {
                    let line = format!("term,{},{},{}", m, power, crossings);
                    let mut seen = hits.lock().unwrap();
                    if seen.insert(line.clone()) {
                        let names: Vec<String> = chosen.iter().map(|&i| self.tangles[i].twists.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(".")).collect();
                        println!("{},{},{}", line, shift, names.join("/"));
                    }
                }
            }
        }
        // V - 1: subtract 1 from the coefficient of t^0, if that power is present.
        let mut minus = coefficients.clone();
        let zero_at = -low;
        if zero_at >= 0 && (zero_at as usize) < minus.len() {
            minus[zero_at as usize] -= 1;
        } else {
            return; // V has no constant term, so V - 1 has the coefficient -1.
        }
        if minus.iter().all(|&v| v == 0) {
            return; // V is exactly 1: an unknot.
        }
        for &m in &self.moduli {
            if minus.iter().all(|&v| v % m as i64 == 0) {
                let names: Vec<String> = chosen.iter().map(|&i| self.tangles[i].twists.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(".")).collect();
                let line = format!("{},{},{},{},{},{}", m, crossings, shift, names.join("/"), low, coefficients.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" "));
                if hits.lock().unwrap().insert(line.clone()) {
                    println!("{}", line);
                }
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 7 {
        eprintln!("usage: montesinos-scan WORKERS TANGLES MAX_CROSSINGS MAX_SHIFT MODULUS_1 MODULUS_2");
        std::process::exit(2);
    }
    let workers: usize = args[1].parse().unwrap();
    let count: usize = args[2].parse().unwrap();
    let max_crossings: i32 = args[3].parse().unwrap();
    let max_shift: i32 = args[4].parse().unwrap();
    let moduli = [args[5].parse::<u32>().unwrap(), args[6].parse::<u32>().unwrap()];
    let product = moduli[0] * moduli[1];
    // Sums of 128 products of two numbers below `product` must fit in 32 bits.
    assert!(count >= 2 && (product as u64) * (product as u64) * 128 < u32::MAX as u64, "moduli too large");

    // Every tangle with 2 or more crossings that leaves room for the other tangles.
    let largest = max_crossings - 2 * (count as i32 - 1);
    let mut tangles = Vec::new();
    let mut seen = HashSet::new();
    for crossings in 2..=largest {
        for composition in even_compositions(crossings) {
            for sign in [1, -1] {
                let twists: Vec<i32> = composition.iter().map(|c| sign * c).collect();
                let exact = rational(&twists);
                // Different twists can give the same diagram value; keep one of each.
                if !seen.insert(fingerprint(&exact)) {
                    continue;
                }
                let d = loop_value();
                let a = exact.0.folded(product as i64, 0);
                let b = exact.1.folded(product as i64, (a.class + 2) & 3);
                let a_plus_db = exact.0.add(&d.mul(&exact.1)).folded(product as i64, a.class);
                let twists: Box<[i8]> = twists.iter().map(|&c| c as i8).collect();
                tangles.push(Tangle { twists, crossings, a, b, a_plus_db });
            }
        }
    }
    let mut first_with = vec![0usize; max_crossings as usize + 2];
    for c in 0..first_with.len() {
        first_with[c] = tangles.iter().take_while(|t| t.crossings <= c as i32).count();
    }
    eprintln!("{} rational tangles with 2 to {} crossings", tangles.len(), largest);
    let search = Search { tangles, first_with, count, max_crossings, moduli, product, d: loop_value().folded(product as i64, 2), no_quick: std::env::var("MONTESINOS_NO_QUICK").is_ok() };

    // One job per (shift, first tangle); the workers take jobs from a shared counter.
    let shifts: Vec<i32> = (-max_shift..=max_shift).collect();
    let jobs = shifts.len() * search.tangles.len();
    let next = AtomicUsize::new(0);
    let tested_all = AtomicU64::new(0);
    let passed_all = AtomicU64::new(0);
    let hits = Mutex::new(HashSet::new());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let (mut tested, mut passed) = (0u64, 0u64);
                loop {
                    let job = next.fetch_add(1, Ordering::Relaxed);
                    if job >= jobs {
                        break;
                    }
                    let shift = shifts[job % shifts.len()];
                    let first = job / shifts.len();
                    let t = &search.tangles[first];
                    let used = shift.abs() + t.crossings;
                    if used + 2 * (search.count as i32 - 1) > search.max_crossings {
                        continue;
                    }
                    // The ring starts with `shift` single crossings and the first tangle.
                    let start = tangle_sum(&rational(&[shift]), &t.exact());
                    let alpha = start.0.folded(search.product as i64, 0);
                    let beta = start.1.folded(search.product as i64, (alpha.class + 2) & 3);
                    search.descend(&mut vec![first], &alpha, &beta, used, shift, &mut tested, &mut passed, &hits);
                }
                tested_all.fetch_add(tested, Ordering::Relaxed);
                passed_all.fetch_add(passed, Ordering::Relaxed);
            });
        }
    });
    eprintln!(
        "{} tangles in a ring, at most {} crossings, shift up to {}: {} rings tested, {} passed the quick test, {} different hit lines",
        count,
        max_crossings,
        max_shift,
        tested_all.load(Ordering::Relaxed),
        passed_all.load(Ordering::Relaxed),
        hits.lock().unwrap().len()
    );
}
