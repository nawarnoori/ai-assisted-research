// Paper A uses this for test (c), the replacement of several crossings. How to run it: see README.md of the paper folder.
//! A faster form of twist-search for one prime number P: make new knots from the knots of
//! a table by twisting, and record those whose Jones polynomial is 1 modulo P.
//!
//! Usage:   twist-fast WORKERS PLACES MAXIMUM_ROW PRIME < seeds.csv > records.csv
//!
//! The search is the one of twist-search.rs (read its heading first), and the output lines
//! have the same form, but only lines of the kind "one" whose g is divisible by PRIME are
//! written; the "single term" lines of twist-search are not looked for.
//!
//! What is different is how a twisted knot is tested. twist-search builds the whole
//! bracket polynomial of every twisted knot. This program first works with one number per
//! polynomial: its value at a fixed element alpha of the finite field with PRIME^4
//! elements (put alpha for the variable A and reduce the coefficients modulo PRIME). Sums
//! and products of polynomials become sums and products of these values. A twisted knot
//! with Jones polynomial 1 modulo PRIME must give one particular value, which depends only
//! on its writhe. Only for the twisted knots that give that value are the polynomials
//! built, exactly as in twist-search, and tested exactly. Nothing is lost, and a knot that
//! is not 1 modulo PRIME gets through by chance about once in PRIME^4 times.
//!
//! alpha is chosen so that t = alpha^-4 is not a root of (1 - t)(1 - t^3)(1 + t^2), which
//! divides V - 1 for every knot and would make the test pass always. The field and its
//! tables are the ones of anchored-fast.rs.
//!
//! The progress line: "tested" is every twisted knot looked at, "passed" those that gave
//! the right value and were then examined exactly; the g counts refer to the latter only.

#[path = "../bracket.rs"]
mod bracket;

use std::io::{self, BufRead, Write};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};

/// Powers of A from -WIDE_OFFSET to WIDE_OFFSET - 1 are stored for the twisted knots,
/// which have many more crossings than the seed knots.
const WIDE_OFFSET: i32 = 4096;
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
    let mut values = [0i64; 2048];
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

/// The two weights of a row.
type Weights = [Vec<(i32, i64)>; 2];

/// The finite field with p^4 elements, with tables for its arithmetic, and the values
/// needed for the two quick tests. An element is stored as a number below p^4 whose four
/// digits in base p are the coefficients of a polynomial of degree below 4.
/// Marks "1 + g^k is 0" in the table `zech`.
const NO_LOG: u16 = u16::MAX;

struct Field {
    p: usize,
    q: usize,
    /// zech[k] is the logarithm of 1 + g^k for the generator g, or NO_LOG when that sum is
    /// 0. With it a sum of two non-zero elements needs only small tables:
    /// g^i + g^j = g^(i + zech[j - i]). A table of all q * q sums would be 11.5 MB for
    /// p = 7, too large for the processor's fast memory, and made every addition slow.
    zech: Vec<u16>,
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
            // The order of alpha: the largest divisor n of q - 1 that does not divide 48
            // (so alpha^-4 is no root of (1-t)(1-t^3)(1+t^2)) and for which alpha lies in
            // no smaller field (p has order 4 modulo n). anchored-fast.rs takes the
            // smallest such n, which its test of the unknotted diagram needs. Here a large
            // order is better: with the smallest one (5 for p = 7) the values are far from
            // evenly spread, and about 1 knot in 100 passed the quick test by chance
            // instead of 1 in p^4.
            let mut order = 0;
            for n in (5..q).rev() {
                if (q - 1) % n == 0 && 48 % n != 0 && (p * p) % n != 1 && p % n != 1 {
                    order = n;
                    break;
                }
            }
            assert!(order > 0);
            let mut zech = vec![NO_LOG; q - 1];
            for k in 0..q - 1 {
                let total = sum[q + exp[k] as usize];     // 1 + g^k; the element 1 has number 1.
                if total != 0 {
                    zech[k] = log[total as usize];
                }
            }
            let step = (q - 1) / order;
            let alpha_powers: Vec<u16> = (0..order).map(|k| exp[k * step]).collect();
            let minus_one = if p == 2 { 1 } else { p - 1 };
            let mut field = Field { p, q, zech, log, exp, order, alpha_powers, is_unit: vec![false; q], target: Vec::new() };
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
        if a == 0 {
            return b;
        }
        if b == 0 {
            return a;
        }
        let (i, j) = (self.log[a as usize] as usize, self.log[b as usize] as usize);
        // j - i modulo q - 1, kept non-negative.
        let difference = if j >= i { j - i } else { j + self.q - 1 - i };
        let z = self.zech[difference];
        if z == NO_LOG { 0 } else { self.exp[i + z as usize] }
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
}

/// What one seed knot produced: the output lines, and how often each g from 0 to 12 came
/// up (larger values are counted under 12).
struct Outcome {
    lines: String,
    counts: [u64; 13],
    /// Twisted knots looked at with the quick test, and those that passed it.
    tested: u64,
    passed: u64,
}

struct Search<'a> {
    settings: &'a Settings,
    name: &'a str,
    signature: &'a str,
    diagram: &'a bracket::Diagram,
    chosen: Vec<usize>,
    /// For every choice (n, direction), the two row weights.
    options: &'a [(i32, usize, [Vec<(i32, i64)>; 2])],
    /// Scratch polynomials, one list per level, so that nothing is allocated in the loops.
    levels: Vec<Vec<Wide>>,
    picked: Vec<usize>,
    outcome: Outcome,
    field: &'a Field,
    /// The same lists as `levels`, holding field values in place of polynomials.
    quick_levels: Vec<Vec<u16>>,
    /// The field values of the two weights of every option.
    quick_options: &'a [[u16; 2]],
}

impl<'a> Search<'a> {
    /// The search over the rows on field values. It mirrors `descend`; at the end it
    /// compares the value of the twisted knot with the one that Jones polynomial 1 gives.
    fn quick_descend(&mut self, level: usize, writhe: i32) {
        let places = self.settings.places;
        let field = self.field;
        if level == places {
            if self.picked.iter().all(|&option| self.options[option].0 == 1) {
                return;
            }
            self.outcome.tested += 1;
            if self.quick_levels[places][0] == field.target[writhe.rem_euclid(2 * field.order as i32) as usize] {
                self.outcome.passed += 1;
                self.exact();
            }
            return;
        }
        let remaining = 1usize << (places - level - 1);
        let sign = self.diagram.signs[self.chosen[level]];
        if level + 1 == places {
            // The last place: every option gives one twisted knot. This loop does the same
            // as the general code below followed by the test at the top of this function,
            // without a function call per knot. Almost all the running time is spent here.
            let (first, second) = (self.quick_levels[level][0], self.quick_levels[level][1]);
            let unchanged_so_far = self.picked[..level].iter().all(|&option| self.options[option].0 == 1);
            let period = 2 * field.order as i32;
            for option in 0..self.options.len() {
                let n = self.options[option].0;
                // The knot in which every row has one crossing is the seed itself.
                if unchanged_so_far && n == 1 {
                    continue;
                }
                self.outcome.tested += 1;
                let weights = self.quick_options[option];
                let value = field.plus(field.times(first, weights[0]), field.times(second, weights[1]));
                if value == field.target[(writhe + (n - 1) * sign).rem_euclid(period) as usize] {
                    self.outcome.passed += 1;
                    self.picked[level] = option;
                    self.exact();
                }
            }
            return;
        }
        for option in 0..self.options.len() {
            let weights = self.quick_options[option];
            let (upper, lower) = self.quick_levels.split_at_mut(level + 1);
            let source = &upper[level];
            let target = &mut lower[0];
            for rest in 0..remaining {
                target[rest] = field.plus(field.times(source[rest], weights[0]), field.times(source[remaining + rest], weights[1]));
            }
            self.picked[level] = option;
            self.quick_descend(level + 1, writhe + (self.options[option].0 - 1) * sign);
        }
    }

    /// Build the polynomials for the rows in `picked` and examine the knot exactly.
    fn exact(&mut self) {
        let places = self.settings.places;
        for level in 0..places {
            let remaining = 1usize << (places - level - 1);
            let weights = &self.options[self.picked[level]].2;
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

    /// Fix the row at place `level` in every possible way. `levels[level]` holds one
    /// polynomial for every way of opening the places from `level` onwards; fixing a row
    /// halves that list.
    fn descend(&mut self, level: usize) {
        if level == self.settings.places {
            self.evaluate();
            return;
        }
        let remaining = 1usize << (self.settings.places - level - 1);
        for option in 0..self.options.len() {
            let weights = &self.options[option].2;
            let (upper, lower) = self.levels.split_at_mut(level + 1);
            let source = &upper[level];
            let target = &mut lower[0];
            for rest in 0..remaining {
                target[rest].clear();
                // The way of opening place `level` is the highest bit of the index.
                target[rest].add_product(&source[rest], &weights[0]);
                target[rest].add_product(&source[remaining + rest], &weights[1]);
            }
            self.picked[level] = option;
            self.descend(level + 1);
        }
    }

    fn evaluate(&mut self) {
        // Leave out the seed knot itself.
        if self.picked.iter().all(|&option| self.options[option].0 == 1) {
            return;
        }
        let mut writhe = self.diagram.writhe;
        let mut crossings = self.diagram.crossings.len() as i32;
        for (place, &option) in self.picked.iter().enumerate() {
            let n = self.options[option].0;
            writhe += (n - 1) * self.diagram.signs[self.chosen[place]];
            crossings += n.abs() - 1;
        }
        let poly = &self.levels[self.settings.places][0];
        let verdict = match examine(poly, writhe, self.settings.minimum_g) {
            Some(verdict) => verdict,
            None => {
                self.outcome.lines.push_str(&format!("{},{},ERROR not a knot polynomial\n", self.name, self.signature));
                return;
            }
        };
        self.outcome.counts[verdict.one.min(12) as usize] += 1;
        for (kind, g) in [("one", verdict.one)] {
            if g == 0 || g % self.settings.minimum_g != 0 {
                continue;
            }
            let rows: Vec<String> = self
                .picked
                .iter()
                .enumerate()
                .map(|(place, &option)| format!("{}:{}:{}", self.chosen[place], self.options[option].1, self.options[option].0))
                .collect();
            self.outcome.lines.push_str(&format!(
                "{},{},{},{},{},{},{}\n",
                self.name, self.signature, rows.join(" "), crossings, kind, g, jones_text(poly, writhe)
            ));
        }
    }
}

fn handle_seed(line: &str, settings: &Settings, options: &[(i32, usize, [Vec<(i32, i64)>; 2])], field: &Field, quick_options: &[[u16; 2]]) -> Outcome {
    let outcome = Outcome { lines: String::new(), counts: [0; 13], tested: 0, passed: 0 };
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
    let places = settings.places;
    let levels: Vec<Vec<Wide>> = (0..=places).map(|level| vec![Wide::zero(); 1 << (places - level)]).collect();
    let mut search = Search {
        settings, name, signature, diagram: &diagram, chosen: vec![0; places], options,
        levels, picked: vec![0; places], outcome,
        field,
        quick_levels: (0..=places).map(|level| vec![0u16; 1 << (places - level)]).collect(),
        quick_options,
    };
    // Go through every increasing choice of `places` crossings.
    let mut chosen: Vec<usize> = (0..places).collect();
    if n < places {
        return search.outcome;
    }
    loop {
        // One bracket for every way of opening the chosen crossings. Bit k of the index,
        // counted from the top, says how place k is opened (0 = the way that carries A).
        let mut ok = true;
        for ways in 0..(1usize << places) {
            let opened: Vec<(usize, bool)> = (0..places)
                .map(|place| (chosen[place], (ways >> (places - 1 - place)) & 1 == 0))
                .collect();
            match bracket::kauffman_bracket(&diagram, &opened) {
                Some(poly) => search.levels[0][ways] = Wide::from_bracket(&poly),
                None => ok = false,
            }
        }
        if ok {
            search.chosen.copy_from_slice(&chosen);
            for ways in 0..(1usize << places) {
                search.quick_levels[0][ways] = field.value_of_wide(&search.levels[0][ways]);
            }
            let writhe = search.diagram.writhe;
            search.quick_descend(0, writhe);
        }
        // Step to the next choice of crossings.
        let mut position = places;
        loop {
            if position == 0 {
                return search.outcome;
            }
            position -= 1;
            if chosen[position] < n - places + position {
                chosen[position] += 1;
                for later in position + 1..places {
                    chosen[later] = chosen[later - 1] + 1;
                }
                break;
            }
        }
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments.len() != 4 {
        eprintln!("usage: twist-fast WORKERS PLACES MAXIMUM_ROW PRIME < seeds.csv > records.csv");
        std::process::exit(2);
    }
    let workers: usize = arguments[0].parse().unwrap();
    let settings = Arc::new(Settings {
        places: arguments[1].parse().unwrap(),
        maximum_row: arguments[2].parse().unwrap(),
        minimum_g: arguments[3].parse().unwrap(),
    });
    assert!(settings.places >= 1 && settings.places <= 6, "PLACES must be from 1 to 6");
    assert!([2, 3, 5, 7, 11, 13].contains(&settings.minimum_g), "PRIME must be 2, 3, 5, 7, 11 or 13");
    let mut options = Vec::new();
    let mut n = -settings.maximum_row;
    while n <= settings.maximum_row {
        if n % 2 != 0 {
            for direction in 0..2 {
                options.push((n, direction, row_weights(n, direction)));
            }
        }
        n += 1;
    }
    let field = Arc::new(Field::new(settings.minimum_g as usize));
    let quick_options: Arc<Vec<[u16; 2]>> = Arc::new(options.iter().map(|option| field.values_of_weights(&option.2)).collect());
    eprintln!("field with {} elements, alpha of order {}", field.q, field.order);
    let options = Arc::new(options);

    let (seed_sender, seed_receiver) = mpsc::sync_channel::<String>(workers * 4);
    let seed_receiver = Arc::new(Mutex::new(seed_receiver));
    let (result_sender, result_receiver) = mpsc::channel::<Outcome>();
    let mut handles = Vec::new();
    for _ in 0..workers {
        let seed_receiver = Arc::clone(&seed_receiver);
        let result_sender = result_sender.clone();
        let settings = Arc::clone(&settings);
        let options = Arc::clone(&options);
        let (field, quick_options) = (Arc::clone(&field), Arc::clone(&quick_options));
        handles.push(std::thread::spawn(move || loop {
            let line = match seed_receiver.lock().unwrap().recv() {
                Ok(line) => line,
                Err(_) => break,
            };
            if result_sender.send(handle_seed(&line, &settings, &options, &field, &quick_options)).is_err() {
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
        let (mut tested, mut passed) = (0u64, 0u64);
        let report = |seeds: u64, tested: u64, passed: u64, counts: &[u64; 13], seconds: f64| {
            let list: Vec<String> = (0..13).filter(|&g| g != 1 && counts[g] > 0).map(|g| format!("g={}{}: {}", g, if g == 12 { "+" } else { "" }, counts[g])).collect();
            eprintln!("{} seeds, {} tested, {} passed, {:.0} seconds; {}", seeds, tested, passed, seconds, list.join(", "));
        };
        for outcome in result_receiver {
            seeds += 1;
            tested += outcome.tested;
            passed += outcome.passed;
            for g in 0..13 {
                counts[g] += outcome.counts[g];
            }
            stdout.write_all(outcome.lines.as_bytes()).unwrap();
            stdout.flush().unwrap();
            if seeds >= next_report {
                report(seeds, tested, passed, &counts, started.elapsed().as_secs_f64());
                next_report = (next_report * 2).min(next_report + 2000);
            }
        }
        report(seeds, tested, passed, &counts, started.elapsed().as_secs_f64());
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
