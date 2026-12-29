// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! A faster form of anchored-twist for one prime number P: it looks for a knot that one
//! crossing change unknots and whose Jones polynomial is 1 modulo P.
//!
//! Usage:   anchored-fast WORKERS PLACES MAXIMUM_ROW PRIME [open] < seeds.csv > records.csv
//!
//! The search is the one of anchored-twist.rs (read its heading first): anchors, safe
//! places, and every choice of rows at up to PLACES safe places. The output lines have the
//! same form, and only lines with g divisible by PRIME are written.
//!
//! What is different is how a twisted knot is tested. anchored-twist builds the whole
//! bracket polynomial of every twisted knot. This program first works with one number per
//! polynomial: the value of the polynomial at a fixed element alpha of the finite field
//! with PRIME^4 elements (put alpha for the variable A and reduce the coefficients modulo
//! PRIME). Sums and products of polynomials become sums and products of these values, so
//! the whole search over the rows is done on single field elements. A twisted knot can
//! only be a piece for PRIME if
//!   1. the value for the diagram with the anchor exchanged (or opened) is plus or minus a
//!      power of alpha, as it must be when that diagram has polynomial 1, and
//!   2. the value for the knot itself is the one that Jones polynomial 1 would give
//!      (or, with `open`, the value of b + (A^2 + A^-2) u is 0).
//! Only for the few twisted knots that pass both tests are the polynomials built, exactly
//! as in anchored-twist, and tested exactly. A knot that is a piece for PRIME always
//! passes, so nothing is lost; a knot that is not passes test 2 by chance about once in
//! PRIME^4 times.
//!
//! alpha is chosen with a small multiplicative order, so that test 1 is sharp (few field
//! elements are plus or minus a power of alpha), and so that t = alpha^-4 is not a root of
//! (1 - t)(1 - t^3)(1 + t^2), which divides V - 1 for every knot and would make test 2
//! pass always.
//!
//! The progress line counts differently from anchored-twist: "tested" is every twisted
//! knot looked at, "anchor lost" those failing test 1, "passed" those that passed both
//! tests and were then examined exactly; the g counts refer to the latter only.

#[path = "../bracket.rs"]
mod bracket;

use std::io::{self, BufRead, Write};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};

/// Powers of A from -WIDE_OFFSET to WIDE_OFFSET - 1 are stored for the twisted knots,
/// which have many more crossings than the seed knots.
const WIDE_OFFSET: i32 = 512;
const WIDE_LENGTH: usize = 2 * WIDE_OFFSET as usize;

/// A polynomial in A and 1/A with room for the twisted knots.
#[derive(Clone)]
struct Wide {
    cells: Vec<i64>,
    low: usize,
    high: usize,
}

impl Wide {
    fn zero() -> Wide {
        Wide { cells: vec![0; WIDE_LENGTH], low: WIDE_LENGTH, high: 0 }
    }

    fn from_bracket(poly: &bracket::Poly) -> Wide {
        let mut wide = Wide::zero();
        if poly.low <= poly.high {
            let shift = (WIDE_OFFSET - bracket::OFFSET) as usize;
            for cell in poly.low..=poly.high {
                wide.cells[cell + shift] = poly.cells[cell];
            }
            wide.low = poly.low + shift;
            wide.high = poly.high + shift;
        }
        wide
    }

    fn clear(&mut self) {
        if self.low <= self.high {
            for cell in &mut self.cells[self.low..=self.high] {
                *cell = 0;
            }
        }
        self.low = WIDE_LENGTH;
        self.high = 0;
    }

    /// Add `source` times the short polynomial `weight` (a list of powers and coefficients).
    fn add_product(&mut self, source: &Wide, weight: &[(i32, i64)]) {
        if source.low > source.high {
            return;
        }
        for &(power, coefficient) in weight {
            let low = (source.low as i32 + power) as usize;
            let high = (source.high as i32 + power) as usize;
            self.low = self.low.min(low);
            self.high = self.high.max(high);
            let target = &mut self.cells[low..=high];
            let values = &source.cells[source.low..=source.high];
            for (cell, value) in target.iter_mut().zip(values) {
                *cell += coefficient * value;
            }
        }
    }
}

/// The two weights with which a row of n crossings equals the two openings of the original
/// crossing: first the weight of the opening that normally carries A, then of the other.
///
/// In direction 0, opening a crossing of the row the first way leaves the rest of the row
/// in place, and opening it the other way turns each remaining crossing into a small kink
/// worth -A^-3 (or -A^3 for a row of the opposite kind). Direction 1 is the same with the
/// two ways exchanged.
fn row_weights(n: i32, direction: usize) -> [Vec<(i32, i64)>; 2] {
    let keep: i32 = if (n > 0) == (direction == 0) { 1 } else { -1 };
    let count = n.abs();
    let weight_keep = vec![(keep * count, 1i64)];
    let mut weight_other = Vec::new();
    for kept in 0..count {
        let kinks = count - 1 - kept;
        let sign = if kinks % 2 == 0 { 1 } else { -1 };
        weight_other.push((keep * kept - keep - 3 * keep * kinks, sign));
    }
    if direction == 0 { [weight_keep, weight_other] } else { [weight_other, weight_keep] }
}

fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// What was found out about one twisted knot.
struct Verdict {
    /// The largest number dividing every coefficient of V - 1; 0 when V is exactly 1.
    one: i64,
    /// The largest number that divides every coefficient of V except one, if that is at
    /// least the smallest size asked for and the remaining coefficient is not the constant
    /// term; otherwise 0.
    single_term: i64,
}

/// Examine the Jones polynomial V belonging to the bracket `poly` of a diagram with the
/// given writhe. Returns None if the bracket is not that of a knot (a sign that something
/// is wrong). `minimum` is the smallest number worth reporting for the single-term test.
fn examine(poly: &Wide, writhe: i32, minimum: i64) -> Option<Verdict> {
    if poly.low > poly.high {
        return None;
    }
    let sign: i64 = if writhe % 2 == 0 { 1 } else { -1 };
    // The coefficients of V in order of the power of t, and the position of the constant
    // term among them. Only every fourth power of A can occur.
    let mut values = [0i64; 96];
    let mut count = 0;
    let mut constant = usize::MAX;
    let first = poly.low as i32 - WIDE_OFFSET + 3 * writhe;
    if first % 4 != 0 {
        return None;
    }
    let mut cell = poly.low;
    while cell <= poly.high {
        if count == values.len() {
            return None;
        }
        if cell as i32 - WIDE_OFFSET + 3 * writhe == 0 {
            constant = count;
        }
        values[count] = sign * poly.cells[cell];
        count += 1;
        // The three cells in between must be empty.
        for between in cell + 1..(cell + 4).min(poly.high + 1) {
            if poly.cells[between] != 0 {
                return None;
            }
        }
        cell += 4;
    }
    let values = &values[..count];

    // Largest number dividing every coefficient of V - 1. Most knots give 1 after two or
    // three coefficients, so the loop stops as soon as that happens.
    let mut one = 0i64;
    if constant == usize::MAX {
        one = 1;
    } else {
        for (index, &value) in values.iter().enumerate() {
            one = gcd(one, if index == constant { value - 1 } else { value });
            if one == 1 {
                break;
            }
        }
    }

    // Single term: leaving out one coefficient, a number of at least `minimum` divides all
    // the others. Walking in from the left, the running gcd first drops below `minimum`
    // at some position; the coefficient left out cannot lie to the right of it. The same
    // from the right. If the two positions differ, no single coefficient will do.
    let mut single_term = 0i64;
    let mut left = 0i64;
    let mut left_stop = count;
    for (index, &value) in values.iter().enumerate() {
        left = gcd(left, value);
        // A running gcd of 0 means only empty positions were seen so far.
        if left != 0 && left < minimum {
            left_stop = index;
            break;
        }
    }
    let mut right = 0i64;
    let mut right_stop = 0;
    for (index, &value) in values.iter().enumerate().rev() {
        right = gcd(right, value);
        if right != 0 && right < minimum {
            right_stop = index;
            break;
        }
    }
    if left_stop == right_stop && left_stop < count && left_stop != constant {
        let mut rest = 0i64;
        for (index, &value) in values.iter().enumerate() {
            if index != left_stop {
                rest = gcd(rest, value);
            }
        }
        if rest >= minimum {
            single_term = rest;
        }
    }
    Some(Verdict { one, single_term })
}

/// The Jones polynomial as text, in the same form as jones-scan writes it.
fn jones_text(poly: &Wide, writhe: i32) -> String {
    let sign: i64 = if writhe % 2 == 0 { 1 } else { -1 };
    let mut terms: Vec<(i32, i64)> = Vec::new();
    for cell in poly.low..=poly.high {
        if poly.cells[cell] != 0 {
            terms.push(((cell as i32 - WIDE_OFFSET + 3 * writhe) / 4, sign * poly.cells[cell]));
        }
    }
    let low = terms.iter().map(|t| t.0).min().unwrap();
    let high = terms.iter().map(|t| t.0).max().unwrap();
    let mut coefficients = vec![0i64; (high - low + 1) as usize];
    for (power, value) in terms {
        coefficients[(power - low) as usize] = value;
    }
    let list: Vec<String> = coefficients.iter().map(|c| c.to_string()).collect();
    format!("{}|{}", low, list.join(" "))
}

/// The finite field with p^4 elements, with tables for its arithmetic, and the values
/// needed for the two quick tests. An element is stored as a number below p^4 whose four
/// digits in base p are the coefficients of a polynomial of degree below 4.
struct Field {
    p: usize,
    q: usize,
    /// sum[a * q + b] is a + b.
    sum: Vec<u16>,
    /// log[a] for a != 0, and exp[k] for k below 2(q - 1), with respect to a generator.
    log: Vec<u16>,
    exp: Vec<u16>,
    /// The order of alpha and its powers alpha^0 .. alpha^(order-1).
    order: usize,
    alpha_powers: Vec<u16>,
    /// is_unit[a] says whether a is plus or minus a power of alpha.
    is_unit: Vec<bool>,
    /// target[w mod 2 order] is (-1)^w alpha^(-3w): the bracket value of a diagram of
    /// writhe w whose Jones polynomial is 1.
    target: Vec<u16>,
}

impl Field {
    fn new(p: usize) -> Field {
        let q = p * p * p * p;
        assert!(q <= 65536, "PRIME must be at most 13");
        let digits = |a: usize| [a % p, a / p % p, a / p / p % p, a / p / p / p];
        let number = |d: [usize; 4]| d[0] + p * (d[1] + p * (d[2] + p * d[3]));
        let mut sum = vec![0u16; q * q];
        for a in 0..q {
            for b in 0..q {
                let (x, y) = (digits(a), digits(b));
                sum[a * q + b] = number([(x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2]) % p, (x[3] + y[3]) % p]) as u16;
            }
        }
        // Find a polynomial x^4 = c3 x^3 + c2 x^2 + c1 x + c0 for which the powers of x
        // run through all q - 1 non-zero elements. Then x generates the field.
        for code in 0..q {
            let c = digits(code);
            let mut exp = vec![0u16; 2 * (q - 1)];
            let mut log = vec![0u16; q];
            let mut seen = vec![false; q];
            let mut current = [1usize, 0, 0, 0];
            let mut good = true;
            for k in 0..q - 1 {
                let value = number(current);
                if seen[value] {
                    good = false;
                    break;
                }
                seen[value] = true;
                exp[k] = value as u16;
                exp[k + q - 1] = value as u16;
                log[value] = k as u16;
                // Multiply by x.
                let top = current[3];
                current = [(top * c[0]) % p, (current[0] + top * c[1]) % p, (current[1] + top * c[2]) % p, (current[2] + top * c[3]) % p];
            }
            if !good {
                continue;
            }
            // The order of alpha: the smallest divisor n of q - 1 that does not divide 48
            // (so alpha^-4 is no root of (1-t)(1-t^3)(1+t^2)) and for which alpha lies in
            // no smaller field (p has order 4 modulo n).
            let mut order = 0;
            for n in 5..q {
                if (q - 1) % n == 0 && 48 % n != 0 && (p * p) % n != 1 && p % n != 1 {
                    order = n;
                    break;
                }
            }
            assert!(order > 0);
            let step = (q - 1) / order;
            let alpha_powers: Vec<u16> = (0..order).map(|k| exp[k * step]).collect();
            let minus_one = if p == 2 { 1 } else { p - 1 };
            let mut field = Field { p, q, sum, log, exp, order, alpha_powers, is_unit: vec![false; q], target: Vec::new() };
            for k in 0..order {
                let power = field.alpha_powers[k];
                let negative = field.times(power, minus_one as u16);
                field.is_unit[power as usize] = true;
                field.is_unit[negative as usize] = true;
            }
            for w in 0..2 * order {
                let power = field.alpha_powers[(order * 3 - (3 * w) % order) % order];
                let value = if w % 2 == 0 { power } else { field.times(power, minus_one as u16) };
                field.target.push(value);
            }
            return field;
        }
        panic!("no generator found");
    }

    #[inline]
    fn plus(&self, a: u16, b: u16) -> u16 {
        self.sum[a as usize * self.q + b as usize]
    }

    #[inline]
    fn times(&self, a: u16, b: u16) -> u16 {
        if a == 0 || b == 0 {
            0
        } else {
            self.exp[self.log[a as usize] as usize + self.log[b as usize] as usize]
        }
    }

    /// The value of sum of coefficient * A^power at A = alpha.
    fn value_of_terms(&self, terms: impl Iterator<Item = (i32, i64)>) -> u16 {
        // Add up the coefficients of the powers that agree modulo the order of alpha.
        let mut sums = vec![0i64; self.order];
        for (power, coefficient) in terms {
            sums[power.rem_euclid(self.order as i32) as usize] += coefficient % self.p as i64;
        }
        let mut value = 0u16;
        for (k, &total) in sums.iter().enumerate() {
            let scalar = total.rem_euclid(self.p as i64) as u16;
            value = self.plus(value, self.times(scalar, self.alpha_powers[k]));
        }
        value
    }

    fn value_of_wide(&self, poly: &Wide) -> u16 {
        if poly.low > poly.high {
            return 0;
        }
        self.value_of_terms((poly.low..=poly.high).map(|cell| (cell as i32 - WIDE_OFFSET, poly.cells[cell])))
    }

    fn value_of_weight(&self, weight: &[(i32, i64)]) -> u16 {
        self.value_of_terms(weight.iter().copied())
    }

    fn values_of_weights(&self, weights: &Weights) -> [u16; 2] {
        [self.value_of_weight(&weights[0]), self.value_of_weight(&weights[1])]
    }
}

struct Settings {
    places: usize,
    maximum_row: i32,
    minimum_g: i64,
    /// True when anchors are crossings whose opening gives the unknot; false when they
    /// are crossings whose exchange gives the unknot.
    open: bool,
}

/// The two weights of a row, for each of the two directions.
type Weights = [Vec<(i32, i64)>; 2];

/// What one seed diagram produced: the output lines and the numbers for the progress line.
struct Outcome {
    lines: String,
    /// Crossings whose exchange gives polynomial 1.
    anchors: u64,
    /// Safe places found, added up over all anchors.
    safe_places: u64,
    /// Combinations of rows after which the anchor no longer gives polynomial 1.
    spoiled: u64,
    /// Twisted knots looked at with the quick tests, and those that passed both.
    tested: u64,
    passed: u64,
    /// How often each g from 0 to 12 came up among the twisted knots whose anchor still
    /// works (larger values are counted under 12; 0 means the polynomial is exactly 1).
    counts: [u64; 13],
}

/// The search over the rows at one choice of safe places for one anchor.
struct Family<'a> {
    settings: &'a Settings,
    name: &'a str,
    signature: &'a str,
    diagram: &'a bracket::Diagram,
    anchor: usize,
    /// The text that names the anchor at the end of an output line.
    anchor_text: &'a str,
    /// The crossing and the direction of each chosen place.
    places: Vec<(usize, usize)>,
    /// For every row length n, the weights in direction 0 and in direction 1.
    rows: &'a [(i32, [Weights; 2])],
    /// The weights of a crossing left as it is.
    keep: &'a Weights,
    /// The weights that turn the two openings of the anchor into the diagram that must
    /// be an unknot: those of an exchanged crossing, or 1 for one opening and nothing for
    /// the other.
    unknotting: &'a Weights,
    /// Only used with anchors of the opening kind: the weights that turn the two openings
    /// of the anchor into b + (A^2 + A^-2) u, the polynomial that g is read from.
    piece_test: &'a Weights,
    /// Scratch polynomials, one list per level, so that nothing is allocated in the loops.
    /// `levels[level]` holds one polynomial for every way of opening the places from
    /// `level` onwards and the anchor; the anchor is the lowest bit of the index.
    levels: Vec<Vec<Wide>>,
    scratch: Wide,
    test: Wide,
    picked: Vec<usize>,
    outcome: &'a mut Outcome,
    field: &'a Field,
    /// The same lists as `levels`, holding field values in place of polynomials.
    quick_levels: Vec<Vec<u16>>,
    /// Field values of the weights: of each row (per direction), of a crossing left as it
    /// is, of the weights in `unknotting` and of those in `piece_test`.
    quick_rows: &'a [[[u16; 2]; 2]],
    quick_keep: [u16; 2],
    quick_unknotting: [u16; 2],
    quick_piece_test: [u16; 2],
}

impl<'a> Family<'a> {
    /// The search over the rows on field values. It mirrors `descend`, and at the end
    /// applies the two quick tests described at the top of this file.
    fn quick_descend(&mut self, level: usize, writhe: i32) {
        let count = self.places.len();
        let field = self.field;
        if level == count {
            // Leave out the seed diagram itself.
            if self.picked.iter().all(|&option| self.rows[option].0 == 1) {
                return;
            }
            self.outcome.tested += 1;
            let (first, second) = (self.quick_levels[count][0], self.quick_levels[count][1]);
            let unknot = field.plus(field.times(first, self.quick_unknotting[0]), field.times(second, self.quick_unknotting[1]));
            if !field.is_unit[unknot as usize] {
                self.outcome.spoiled += 1;
                return;
            }
            let passes = if self.settings.open {
                field.plus(field.times(first, self.quick_piece_test[0]), field.times(second, self.quick_piece_test[1])) == 0
            } else {
                let knot = field.plus(field.times(first, self.quick_keep[0]), field.times(second, self.quick_keep[1]));
                knot == field.target[writhe.rem_euclid(2 * field.order as i32) as usize]
            };
            if passes {
                self.outcome.passed += 1;
                self.exact();
            }
            return;
        }
        let remaining = 1usize << (count - level);
        let direction = self.places[level].1;
        let sign = self.diagram.signs[self.places[level].0];
        for option in 0..self.rows.len() {
            let weights = self.quick_rows[option][direction];
            let (upper, lower) = self.quick_levels.split_at_mut(level + 1);
            let source = &upper[level];
            let target = &mut lower[0];
            for rest in 0..remaining {
                target[rest] = field.plus(field.times(source[rest], weights[0]), field.times(source[remaining + rest], weights[1]));
            }
            self.picked[level] = option;
            self.quick_descend(level + 1, writhe + (self.rows[option].0 - 1) * sign);
        }
    }

    /// Build the polynomials for the rows in `picked` and examine the knot exactly.
    fn exact(&mut self) {
        let count = self.places.len();
        for level in 0..count {
            let remaining = 1usize << (count - level);
            let weights = &self.rows[self.picked[level]].1[self.places[level].1];
            let (upper, lower) = self.levels.split_at_mut(level + 1);
            let source = &upper[level];
            let target = &mut lower[0];
            for rest in 0..remaining {
                target[rest].clear();
                target[rest].add_product(&source[rest], &weights[0]);
                target[rest].add_product(&source[remaining + rest], &weights[1]);
            }
        }
        self.evaluate();
    }

    /// Fix the row at place `level` in every possible way; this halves the list.
    fn descend(&mut self, level: usize) {
        let count = self.places.len();
        if level == count {
            self.evaluate();
            return;
        }
        let remaining = 1usize << (count - level);
        let direction = self.places[level].1;
        for option in 0..self.rows.len() {
            let weights = &self.rows[option].1[direction];
            let (upper, lower) = self.levels.split_at_mut(level + 1);
            let source = &upper[level];
            let target = &mut lower[0];
            for rest in 0..remaining {
                target[rest].clear();
                target[rest].add_product(&source[rest], &weights[0]);
                target[rest].add_product(&source[remaining + rest], &weights[1]);
            }
            self.picked[level] = option;
            self.descend(level + 1);
        }
    }

    fn evaluate(&mut self) {
        // Leave out the seed diagram itself.
        if self.picked.iter().all(|&option| self.rows[option].0 == 1) {
            return;
        }
        let count = self.places.len();
        let mut writhe = self.diagram.writhe;
        let mut crossings = self.diagram.crossings.len() as i32;
        for (place, &option) in self.picked.iter().enumerate() {
            let n = self.rows[option].0;
            writhe += (n - 1) * self.diagram.signs[self.places[place].0];
            crossings += n.abs() - 1;
        }
        // First the diagram with the anchor exchanged or opened: it must still have
        // polynomial 1.
        self.scratch.clear();
        self.scratch.add_product(&self.levels[count][0], &self.unknotting[0]);
        self.scratch.add_product(&self.levels[count][1], &self.unknotting[1]);
        if !is_unit(&self.scratch) {
            return;
        }
        // Then the twisted knot itself.
        self.scratch.clear();
        self.scratch.add_product(&self.levels[count][0], &self.keep[0]);
        self.scratch.add_product(&self.levels[count][1], &self.keep[1]);
        let verdict = match examine(&self.scratch, writhe, self.settings.minimum_g) {
            Some(verdict) => verdict,
            None => {
                self.outcome.lines.push_str(&format!("{},{},ERROR not a knot polynomial\n", self.name, self.signature));
                return;
            }
        };
        let (kind, g) = if self.settings.open {
            // A second scratch polynomial is used, so that `scratch` still holds the
            // bracket of the knot for the output line.
            self.test.clear();
            self.test.add_product(&self.levels[count][0], &self.piece_test[0]);
            self.test.add_product(&self.levels[count][1], &self.piece_test[1]);
            let mut g = 0i64;
            if self.test.low <= self.test.high {
                for &cell in &self.test.cells[self.test.low..=self.test.high] {
                    g = gcd(g, cell);
                    if g == 1 {
                        break;
                    }
                }
            }
            ("open piece", g)
        } else {
            ("one", verdict.one)
        };
        self.outcome.counts[g.min(12) as usize] += 1;
        if g != 0 && g % self.settings.minimum_g == 0 {
            let rows: Vec<String> = self
                .picked
                .iter()
                .enumerate()
                .map(|(place, &option)| format!("{}:{}:{}", self.places[place].0, self.places[place].1, self.rows[option].0))
                .collect();
            self.outcome.lines.push_str(&format!(
                "{},{},{},{},{},{},{},{}\n",
                self.name, self.signature, rows.join(" "), crossings, kind, g, jones_text(&self.scratch, writhe), self.anchor_text
            ));
        }
    }
}

/// The bracket of the diagram with the listed crossings opened as given, as a wide polynomial.
fn opened_bracket(diagram: &bracket::Diagram, opened: &[(usize, bool)]) -> Option<Wide> {
    bracket::kauffman_bracket(diagram, opened).map(|poly| Wide::from_bracket(&poly))
}

/// True if the polynomial is a single power of A with coefficient 1 or -1. For the bracket
/// of a knot diagram this is the same as Jones polynomial 1.
fn is_unit(poly: &Wide) -> bool {
    if poly.low > poly.high {
        return false;
    }
    let mut seen = false;
    for &cell in &poly.cells[poly.low..=poly.high] {
        if cell != 0 {
            if seen || cell.abs() != 1 {
                return false;
            }
            seen = true;
        }
    }
    seen
}

/// True if `first` with the weights `a` plus `second` with the weights `b` is the bracket
/// of a diagram with Jones polynomial exactly 1.
fn is_trivial(first: &Wide, a: &[(i32, i64)], second: &Wide, b: &[(i32, i64)], scratch: &mut Wide) -> bool {
    scratch.clear();
    scratch.add_product(first, a);
    scratch.add_product(second, b);
    is_unit(scratch)
}

fn handle_seed(line: &str, settings: &Settings, rows: &[(i32, [Weights; 2])], keep: &Weights, exchange: &Weights, three: &[Weights; 2], field: &Field, quick_rows: &[[[u16; 2]; 2]]) -> Outcome {
    let mut outcome = Outcome { lines: String::new(), anchors: 0, safe_places: 0, spoiled: 0, tested: 0, passed: 0, counts: [0; 13] };
    let mut fields = line.split(',');
    let (name, signature) = match (fields.next(), fields.next()) {
        (Some(name), Some(signature)) => (name, signature),
        _ => return outcome,
    };
    let diagram = match bracket::decode(signature) {
        Some(diagram) => diagram,
        None => return outcome,
    };
    let n = diagram.crossings.len();
    let mut scratch = Wide::zero();
    let mut combined = [Wide::zero(), Wide::zero()];
    for anchor in 0..n {
        // Step 1: is this crossing an anchor?
        let (first, second) = match (opened_bracket(&diagram, &[(anchor, true)]), opened_bracket(&diagram, &[(anchor, false)])) {
            (Some(first), Some(second)) => (first, second),
            _ => continue,
        };
        // The weights that give the diagram which must be an unknot, and the anchor's name.
        let opening_first: Weights = [vec![(0, 1)], Vec::new()];
        let opening_second: Weights = [Vec::new(), vec![(0, 1)]];
        let test_first: Weights = [vec![(2, 1), (-2, 1)], vec![(0, 1)]];
        let test_second: Weights = [vec![(0, 1)], vec![(2, 1), (-2, 1)]];
        let (unknotting, piece_test, anchor_text): (&Weights, &Weights, String) = if !settings.open {
            if !is_trivial(&first, &exchange[0], &second, &exchange[1], &mut scratch) {
                continue;
            }
            (exchange, &test_first, format!("anchor={}", anchor))
        } else if is_unit(&first) {
            (&opening_first, &test_first, format!("open={}:0", anchor))
        } else if is_unit(&second) {
            (&opening_second, &test_second, format!("open={}:1", anchor))
        } else {
            continue;
        };
        outcome.anchors += 1;

        // Step 2: the safe places for this anchor.
        let mut safe: Vec<(usize, usize)> = Vec::new();
        for crossing in 0..n {
            if crossing == anchor {
                continue;
            }
            // For each way of opening `crossing`, the bracket with the anchor exchanged or
            // opened.
            let mut ok = true;
            for way in 0..2 {
                let a = opened_bracket(&diagram, &[(crossing, way == 0), (anchor, true)]);
                let b = opened_bracket(&diagram, &[(crossing, way == 0), (anchor, false)]);
                match (a, b) {
                    (Some(a), Some(b)) => {
                        combined[way].clear();
                        combined[way].add_product(&a, &unknotting[0]);
                        combined[way].add_product(&b, &unknotting[1]);
                    }
                    _ => ok = false,
                }
            }
            if !ok {
                continue;
            }
            if !is_trivial(&combined[0], &exchange[0], &combined[1], &exchange[1], &mut scratch) {
                continue;
            }
            for direction in 0..2 {
                if is_trivial(&combined[0], &three[direction][0], &combined[1], &three[direction][1], &mut scratch) {
                    safe.push((crossing, direction));
                }
            }
        }
        outcome.safe_places += safe.len() as u64;
        let count = settings.places.min(safe.len());
        if count == 0 {
            continue;
        }

        // Step 3: every choice of `count` safe places at different crossings.
        let levels: Vec<Vec<Wide>> = (0..=count).map(|level| vec![Wide::zero(); 1 << (count + 1 - level)]).collect();
        let mut family = Family {
            settings, name, signature, diagram: &diagram, anchor, anchor_text: &anchor_text, places: vec![(0, 0); count], rows, keep, unknotting, piece_test,
            levels, scratch: Wide::zero(), test: Wide::zero(), picked: vec![0; count], outcome: &mut outcome,
            field,
            quick_levels: (0..=count).map(|level| vec![0u16; 1 << (count + 1 - level)]).collect(),
            quick_rows,
            quick_keep: field.values_of_weights(keep),
            quick_unknotting: field.values_of_weights(unknotting),
            quick_piece_test: field.values_of_weights(piece_test),
        };
        let mut chosen: Vec<usize> = (0..count).collect();
        loop {
            let distinct = (1..count).all(|place| safe[chosen[place]].0 != safe[chosen[place - 1]].0);
            if distinct {
                // One bracket for every way of opening the chosen crossings and the anchor.
                // Bit k of the index, counted from the top, says how place k is opened
                // (0 = the way that carries A); the lowest bit is the anchor.
                let mut ok = true;
                for ways in 0..(1usize << (count + 1)) {
                    let mut opened: Vec<(usize, bool)> = (0..count)
                        .map(|place| (safe[chosen[place]].0, (ways >> (count - place)) & 1 == 0))
                        .collect();
                    opened.push((anchor, ways & 1 == 0));
                    match opened_bracket(&diagram, &opened) {
                        Some(poly) => family.levels[0][ways] = poly,
                        None => ok = false,
                    }
                }
                if ok {
                    for place in 0..count {
                        family.places[place] = safe[chosen[place]];
                    }
                    for ways in 0..(1usize << (count + 1)) {
                        family.quick_levels[0][ways] = field.value_of_wide(&family.levels[0][ways]);
                    }
                    let writhe = family.diagram.writhe;
                    family.quick_descend(0, writhe);
                }
            }
            // Step to the next choice of safe places.
            let mut position = count;
            let mut finished = false;
            loop {
                if position == 0 {
                    finished = true;
                    break;
                }
                position -= 1;
                if chosen[position] < safe.len() - count + position {
                    chosen[position] += 1;
                    for later in position + 1..count {
                        chosen[later] = chosen[later - 1] + 1;
                    }
                    break;
                }
            }
            if finished {
                break;
            }
        }
    }
    outcome
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments.len() != 4 && !(arguments.len() == 5 && arguments[4] == "open") {
        eprintln!("usage: anchored-fast WORKERS PLACES MAXIMUM_ROW PRIME [open] < seeds.csv > records.csv");
        std::process::exit(2);
    }
    let workers: usize = arguments[0].parse().unwrap();
    let settings = Arc::new(Settings {
        places: arguments[1].parse().unwrap(),
        maximum_row: arguments[2].parse().unwrap(),
        minimum_g: arguments[3].parse().unwrap(),
        open: arguments.len() == 5,
    });
    assert!(settings.places >= 1 && settings.places <= 6, "PLACES must be from 1 to 6");
    assert!([2, 3, 5, 7, 11, 13].contains(&settings.minimum_g), "PRIME must be 2, 3, 5, 7, 11 or 13");
    let mut rows: Vec<(i32, [Weights; 2])> = Vec::new();
    let mut n = -settings.maximum_row;
    while n <= settings.maximum_row {
        if n % 2 != 0 {
            rows.push((n, [row_weights(n, 0), row_weights(n, 1)]));
        }
        n += 1;
    }
    let field = Arc::new(Field::new(settings.minimum_g as usize));
    let quick_rows: Arc<Vec<[[u16; 2]; 2]>> =
        Arc::new(rows.iter().map(|row| [field.values_of_weights(&row.1[0]), field.values_of_weights(&row.1[1])]).collect());
    eprintln!("field with {} elements, alpha of order {}", field.q, field.order);
    let rows = Arc::new(rows);
    let keep = Arc::new(row_weights(1, 0));
    let exchange = Arc::new(row_weights(-1, 0));
    let three = Arc::new([row_weights(3, 0), row_weights(3, 1)]);

    let (seed_sender, seed_receiver) = mpsc::sync_channel::<String>(workers * 4);
    let seed_receiver = Arc::new(Mutex::new(seed_receiver));
    let (result_sender, result_receiver) = mpsc::channel::<Outcome>();
    let mut handles = Vec::new();
    for _ in 0..workers {
        let seed_receiver = Arc::clone(&seed_receiver);
        let result_sender = result_sender.clone();
        let settings = Arc::clone(&settings);
        let (rows, keep, exchange, three) = (Arc::clone(&rows), Arc::clone(&keep), Arc::clone(&exchange), Arc::clone(&three));
        let (field, quick_rows) = (Arc::clone(&field), Arc::clone(&quick_rows));
        handles.push(std::thread::spawn(move || loop {
            let line = match seed_receiver.lock().unwrap().recv() {
                Ok(line) => line,
                Err(_) => break,
            };
            if result_sender.send(handle_seed(&line, &settings, &rows, &keep, &exchange, &three, &field, &quick_rows)).is_err() {
                break;
            }
        }));
    }
    drop(result_sender);

    let writer = std::thread::spawn(move || {
        let started = std::time::Instant::now();
        let stdout = io::stdout();
        let mut stdout = stdout.lock();
        let mut counts = [0u64; 13];
        let (mut seeds, mut next_report) = (0u64, 1u64);
        let (mut anchors, mut safe_places, mut spoiled) = (0u64, 0u64, 0u64);
        let (mut tested, mut passed) = (0u64, 0u64);
        let report = |seeds: u64, anchors: u64, safe_places: u64, tested: u64, spoiled: u64, passed: u64, counts: &[u64; 13], seconds: f64| {
            let list: Vec<String> = (0..13).filter(|&g| g != 1 && counts[g] > 0).map(|g| format!("g={}{}: {}", g, if g == 12 { "+" } else { "" }, counts[g])).collect();
            eprintln!(
                "{} seeds, {} anchors, {} safe places, {} tested, {} anchor lost, {} passed, {:.0} seconds; {}",
                seeds, anchors, safe_places, tested, spoiled, passed, seconds, list.join(", ")
            );
        };
        for outcome in result_receiver {
            seeds += 1;
            anchors += outcome.anchors;
            safe_places += outcome.safe_places;
            spoiled += outcome.spoiled;
            tested += outcome.tested;
            passed += outcome.passed;
            for g in 0..13 {
                counts[g] += outcome.counts[g];
            }
            stdout.write_all(outcome.lines.as_bytes()).unwrap();
            stdout.flush().unwrap();
            if seeds >= next_report {
                report(seeds, anchors, safe_places, tested, spoiled, passed, &counts, started.elapsed().as_secs_f64());
                next_report = (next_report * 2).min(next_report + 20000);
            }
        }
        report(seeds, anchors, safe_places, tested, spoiled, passed, &counts, started.elapsed().as_secs_f64());
        eprintln!("done (g=0 means the polynomial is exactly 1)");
    });

    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.starts_with("name,") || line.is_empty() {
            continue;
        }
        seed_sender.send(line).unwrap();
    }
    drop(seed_sender);
    for handle in handles {
        handle.join().unwrap();
    }
    writer.join().unwrap();
}
