// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! A copy of bracket.rs with larger limits (64 crossings in place of 30), made for
//! twisted-scan. The table scans keep the smaller limits because they are faster.
//! Change bracket.rs first and make this copy again; do not edit it by hand.
//!
//! The Jones polynomial of a knot given by its Regina knot signature.
//!
//! The method is the Kauffman bracket. Every crossing of the diagram can be opened in two
//! ways, one weighted by A and one by 1/A, and every closed loop that results is worth
//! -A^2 - A^-2. Summing over all ways of opening all crossings gives the bracket, and a
//! correction for the diagram's twisting turns it into the Jones polynomial.
//!
//! Summing over all 2^n openings directly is far too slow. Instead the crossings are
//! handled one at a time. After each one the program keeps, for every way the strand ends
//! that are still waiting for their second crossing can be joined up, the total weight of
//! the openings that lead to it. For knots of up to twenty crossings there are only a few
//! dozen such ways at any moment, so the work per knot is small.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// The most crossings a knot may have. The fixed array sizes below depend on it.
const MAX_CROSSINGS: usize = 64;
/// A diagram with n crossings has 2n arcs, numbered from 0.
const MAX_ARCS: usize = 2 * MAX_CROSSINGS;
/// Powers of A from -OFFSET to OFFSET - 1 are stored. With n crossings the powers that
/// occur stay within 3n + 2 in size, which is 194 for the largest knot allowed.
pub const OFFSET: i32 = 200;
pub const LENGTH: usize = 2 * OFFSET as usize;
/// Marks an arc that has no open end at the moment.
const NONE: u8 = 255;

/// The Jones polynomial as the list of its coefficients, starting at t^lowest_power.
pub struct Jones {
    pub lowest_power: i32,
    pub coefficients: Vec<i64>,
}

/// For every arc with an open end, the arc its end is joined to through the part of the
/// diagram handled so far. Arcs with no open end hold NONE.
type Joins = [u8; MAX_ARCS];

/// A polynomial in A and 1/A. Only the cells from `low` to `high` hold meaningful numbers,
/// which saves clearing the whole array every time one is made.
#[derive(Clone)]
pub struct Poly {
    pub cells: [i64; LENGTH],
    pub low: usize,
    pub high: usize,
}

impl Poly {
    fn empty() -> Poly {
        Poly { cells: [0; LENGTH], low: 1, high: 0 }
    }

    fn one() -> Poly {
        let mut poly = Poly::empty();
        poly.cells[OFFSET as usize] = 1;
        poly.low = OFFSET as usize;
        poly.high = OFFSET as usize;
        poly
    }

    /// Add `factor` times `source` times A^shift to this polynomial.
    fn add(&mut self, source: &Poly, shift: i32, factor: i64) {
        if source.low > source.high {
            return;
        }
        let low = (source.low as i32 + shift) as usize;
        let high = (source.high as i32 + shift) as usize;
        if self.low > self.high {
            self.low = low;
            self.high = high;
            for cell in &mut self.cells[low..=high] {
                *cell = 0;
            }
        } else {
            // Clear the cells that come into use for the first time.
            if low < self.low {
                for cell in &mut self.cells[low..self.low] {
                    *cell = 0;
                }
                self.low = low;
            }
            if high > self.high {
                for cell in &mut self.cells[self.high + 1..=high] {
                    *cell = 0;
                }
                self.high = high;
            }
        }
        let target = &mut self.cells[low..=high];
        let values = &source.cells[source.low..=source.high];
        for (cell, value) in target.iter_mut().zip(values) {
            *cell += factor * value;
        }
    }
}

/// A fast, simple hash for the fixed-size `Joins` keys. The standard one is built to
/// resist hostile input, which is not needed here and costs time.
#[derive(Default)]
struct FnvHasher(u64);

impl Hasher for FnvHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        let mut hash = if self.0 == 0 { 0xcbf29ce484222325 } else { self.0 };
        for &byte in bytes {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(0x100000001b3);
        }
        self.0 = hash;
    }
}

/// The value of one character of a knot signature: a-z, A-Z, 0-9, + and - stand for 0 to 63.
fn character_value(character: u8) -> Option<usize> {
    match character {
        b'a'..=b'z' => Some((character - b'a') as usize),
        b'A'..=b'Z' => Some((character - b'A') as usize + 26),
        b'0'..=b'9' => Some((character - b'0') as usize + 52),
        b'+' => Some(62),
        b'-' => Some(63),
        _ => None,
    }
}

/// A knot diagram: for every crossing its four arcs, and the diagram's total twisting.
pub struct Diagram {
    /// The arcs around each crossing, anticlockwise, starting with the arc that arrives on
    /// the lower strand.
    pub crossings: Vec<[u8; 4]>,
    /// +1 for each right-handed crossing and -1 for each left-handed one.
    pub signs: Vec<i32>,
    /// The number of right-handed crossings minus the number of left-handed ones.
    pub writhe: i32,
}

/// Rebuild the diagram from a knot signature.
///
/// The signature holds the number of crossings n, then the crossing met at each of the 2n
/// steps of a walk along the knot, then one bit per step saying whether the walk is on the
/// upper strand there, then one bit per step saying whether that crossing is right-handed.
/// Each character carries six bits, lowest first. Returns None for anything that is not a
/// consistent signature of a knot with at most MAX_CROSSINGS crossings.
pub fn decode(signature: &str) -> Option<Diagram> {
    let values: Vec<usize> = signature.bytes().map(character_value).collect::<Option<_>>()?;
    let n = *values.first()?;
    if n == 0 || n > MAX_CROSSINGS {
        return None;
    }
    let steps = 2 * n;
    let bit_characters = (steps + 5) / 6;
    if values.len() != 1 + steps + 2 * bit_characters {
        return None;
    }
    let crossing_at = &values[1..1 + steps];
    let bit = |array: usize, step: usize| {
        (values[1 + steps + array * bit_characters + step / 6] >> (step % 6)) & 1 == 1
    };

    // The step at which each crossing is passed on the upper and on the lower strand.
    let mut upper_step = vec![usize::MAX; n];
    let mut lower_step = vec![usize::MAX; n];
    for step in 0..steps {
        let crossing = crossing_at[step];
        if crossing >= n {
            return None;
        }
        let slot = if bit(0, step) { &mut upper_step[crossing] } else { &mut lower_step[crossing] };
        if *slot != usize::MAX {
            return None;
        }
        *slot = step;
    }

    // Arc k runs from step k to step k + 1, so the walk arrives at step k on arc k - 1 and
    // leaves on arc k.
    let arriving = |step: usize| ((step + steps - 1) % steps) as u8;
    let leaving = |step: usize| step as u8;
    let mut crossings = Vec::with_capacity(n);
    let mut signs = Vec::with_capacity(n);
    let mut writhe = 0;
    for crossing in 0..n {
        let (upper, lower) = (upper_step[crossing], lower_step[crossing]);
        if upper == usize::MAX || lower == usize::MAX {
            return None;
        }
        let right_handed = bit(1, upper);
        if right_handed != bit(1, lower) {
            return None;
        }
        signs.push(if right_handed { 1 } else { -1 });
        if right_handed {
            writhe += 1;
            crossings.push([arriving(lower), leaving(upper), leaving(lower), arriving(upper)]);
        } else {
            writhe -= 1;
            crossings.push([arriving(lower), arriving(upper), leaving(lower), leaving(upper)]);
        }
    }
    Some(Diagram { crossings, signs, writhe })
}

/// Choose the order in which to handle the crossings. Starting anywhere, always take next
/// the crossing that has the most arcs already waiting, so that as few strand ends as
/// possible are open at any time. The amount of work grows quickly with that number.
fn handling_order(crossings: &[[u8; 4]]) -> Vec<usize> {
    let n = crossings.len();
    let mut open = [false; MAX_ARCS];
    let mut done = vec![false; n];
    let mut order = Vec::with_capacity(n);
    for _ in 0..n {
        let mut best = usize::MAX;
        let mut best_score = -1;
        for crossing in 0..n {
            if done[crossing] {
                continue;
            }
            let score = crossings[crossing].iter().filter(|&&arc| open[arc as usize]).count() as i32;
            if score > best_score {
                best = crossing;
                best_score = score;
            }
        }
        done[best] = true;
        order.push(best);
        for &arc in &crossings[best] {
            open[arc as usize] = !open[arc as usize];
        }
    }
    order
}

/// Join the ends of arcs x and y. An arc that already has an open end is used up; an arc
/// seen for the first time gets an open end that waits for its other crossing. Returns 1
/// if the join closes a loop and 0 otherwise.
#[inline]
fn join(joins: &mut Joins, x: u8, y: u8) -> u32 {
    if x == y {
        return 1;
    }
    let (xi, yi) = (x as usize, y as usize);
    let (partner_x, partner_y) = (joins[xi], joins[yi]);
    match (partner_x != NONE, partner_y != NONE) {
        (true, true) => {
            joins[xi] = NONE;
            joins[yi] = NONE;
            if partner_x == y {
                return 1;
            }
            joins[partner_x as usize] = partner_y;
            joins[partner_y as usize] = partner_x;
            0
        }
        (true, false) => {
            joins[xi] = NONE;
            joins[partner_x as usize] = y;
            joins[yi] = partner_x;
            0
        }
        (false, true) => {
            joins[yi] = NONE;
            joins[partner_y as usize] = x;
            joins[xi] = partner_y;
            0
        }
        (false, false) => {
            joins[xi] = y;
            joins[yi] = x;
            0
        }
    }
}

/// The Kauffman bracket of the diagram, scaled so that a plain circle has bracket 1.
///
/// `opened` may list crossings that are opened in one stated way only, with weight 1,
/// instead of being summed over both ways: (crossing, true) opens it the way that normally
/// carries the weight A, (crossing, false) the way that carries 1/A. The twist search uses
/// this to work out what a row of crossings in place of that crossing would give.
pub fn kauffman_bracket(diagram: &Diagram, opened: &[(usize, bool)]) -> Option<Poly> {
    type Index = HashMap<Joins, usize, BuildHasherDefault<FnvHasher>>;
    let order = handling_order(&diagram.crossings);
    let mut keys: Vec<Joins> = vec![[NONE; MAX_ARCS]];
    let mut polys: Vec<Poly> = vec![Poly::one()];
    let mut next_keys: Vec<Joins> = Vec::new();
    let mut next_polys: Vec<Poly> = Vec::new();
    let mut index: Index = HashMap::default();

    for (position, &crossing) in order.iter().enumerate() {
        let [a, b, c, d] = diagram.crossings[crossing];
        let last = position + 1 == order.len();
        next_keys.clear();
        next_polys.clear();
        index.clear();
        let only = opened.iter().find(|item| item.0 == crossing).map(|item| item.1);
        for (key, poly) in keys.iter().zip(&polys) {
            // The two ways of opening the crossing: joining a to d and b to c carries the
            // weight A, joining a to b and c to d carries the weight 1/A.
            for (first, second, shift) in [((a, d), (b, c), 1), ((a, b), (c, d), -1)] {
                let shift = match only {
                    None => shift,
                    Some(way) if way == (shift == 1) => 0,
                    Some(_) => continue,
                };
                let mut joins = *key;
                let mut loops = join(&mut joins, first.0, first.1) + join(&mut joins, second.0, second.1);
                if last {
                    // The very last join closes the knot's final loop. Leaving that loop
                    // out is what makes a plain circle have bracket 1.
                    if loops == 0 {
                        return None;
                    }
                    loops -= 1;
                }
                let slot = *index.entry(joins).or_insert_with(|| {
                    next_keys.push(joins);
                    next_polys.push(Poly::empty());
                    next_keys.len() - 1
                });
                let target = &mut next_polys[slot];
                // Each closed loop multiplies by -A^2 - A^-2.
                match loops {
                    0 => target.add(poly, shift, 1),
                    1 => {
                        target.add(poly, shift + 2, -1);
                        target.add(poly, shift - 2, -1);
                    }
                    _ => {
                        target.add(poly, shift + 4, 1);
                        target.add(poly, shift, 2);
                        target.add(poly, shift - 4, 1);
                    }
                }
            }
        }
        std::mem::swap(&mut keys, &mut next_keys);
        std::mem::swap(&mut polys, &mut next_polys);
    }
    // When every crossing is handled no strand end is open, so one entry remains.
    if keys.len() != 1 || keys[0].iter().any(|&arc| arc != NONE) {
        return None;
    }
    polys.pop()
}

/// The Jones polynomial of the knot with the given signature, or None if the signature
/// cannot be read.
pub fn jones_from_signature(signature: &str) -> Option<Jones> {
    let diagram = decode(signature)?;
    let bracket = kauffman_bracket(&diagram, &[])?;
    // Multiplying the bracket by (-A^3) to the power of the writhe removes its dependence
    // on how the diagram is drawn. (The usual formula has minus the writhe. The sign is
    // the other way here because the opening weighted by A above is the one the usual
    // formula weights by 1/A.) Substituting t for A^4 then gives the Jones polynomial, so
    // the coefficient of t^k is the coefficient of A^(4k).
    let sign: i64 = if diagram.writhe % 2 == 0 { 1 } else { -1 };
    let mut terms: Vec<(i32, i64)> = Vec::new();
    for cell in bracket.low..=bracket.high {
        let value = bracket.cells[cell];
        if value == 0 {
            continue;
        }
        let power_of_a = cell as i32 - OFFSET + 3 * diagram.writhe;
        if power_of_a % 4 != 0 {
            return None;
        }
        terms.push((power_of_a / 4, sign * value));
    }
    let lowest_power = terms.iter().map(|term| term.0).min()?;
    let highest_power = terms.iter().map(|term| term.0).max()?;
    let mut coefficients = vec![0i64; (highest_power - lowest_power + 1) as usize];
    for (power, value) in terms {
        coefficients[(power - lowest_power) as usize] = value;
    }
    Some(Jones { lowest_power, coefficients })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The 17 crossing knot 17nh_1956596, whose Jones polynomial was confirmed four ways.
    #[test]
    fn known_knot_with_seventeen_crossings() {
        let jones = jones_from_signature("rabcdefgahijklhmndckjnopeblimqgfpoqNOwUYc-l14-p").unwrap();
        let expected = [1, -5, 15, -30, 45, -55, 60, -55, 45, -30, 15, -5];
        let mirrored: Vec<i64> = expected.iter().rev().cloned().collect();
        assert!(
            (jones.lowest_power == 0 && jones.coefficients == expected)
                || (jones.lowest_power == -11 && jones.coefficients == mirrored),
            "got lowest power {} and coefficients {:?}", jones.lowest_power, jones.coefficients
        );
    }
}

