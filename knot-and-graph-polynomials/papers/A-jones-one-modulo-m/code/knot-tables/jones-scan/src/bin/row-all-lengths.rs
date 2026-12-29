// Paper A uses this for test (a), the replacement of a crossing by a row of crossings. How to run it: see README.md of the paper folder.
//! For every crossing of every input knot, decide for ALL row lengths at once whether
//! replacing the crossing by a row of crossings gives Jones polynomial 1 modulo m, or a
//! single power of t modulo m.
//!
//!     row-all-lengths E MODULI TERM_MODULI < knots.csv > hits.csv
//!
//! MODULI and TERM_MODULI are lists such as 5,7 (TERM_MODULI may be -). Each input line is
//! `name,knot_sig`. K(j) is the knot with crossing c replaced by a row of 2j - 1 crossings
//! along which the strands run in opposite directions (see row-families.rs, whose argument
//! E and whose helper code this program shares). Proposition 6.6 gives
//!     V(K(j)) - 1 = x0 + D (s^j - 1) / (s - 1),
//! with x0 = V(K(0)) - 1, D = V(K(1)) - V(K(0)) and s = t^(2 E sign(c)). Multiplying by
//! s - 1, which is never a zero divisor modulo m, shows that V(K(j)) is 1 modulo m exactly
//! when  D s^j = D - (s - 1) x0  modulo m. The right side does not depend on j, and D s^j
//! is D moved by 2j powers of t. So one comparison of two polynomials finds every j, however
//! large. In the same way V(K(j)) = t^k modulo m exactly when
//! D s^j = D - (s - 1)(V(K(0)) - t^k) modulo m, which is tested for k from -80 to 80.
//!
//! Output lines: `name,crossing,j,m,kind,exact`. kind is `one` or `term:k`; j is `every`
//! when D and the right side are both 0 modulo m (then every row length works). exact is
//! `exact` when the equation holds over the whole numbers, so that V(K(j)) is exactly 1.
//! The cases j = 0 with V(K(0)) = 1 and j = 1 (the table knot itself) are not written;
//! they are counted in the summary on the standard error.

#[path = "../bracket_wide.rs"]
#[allow(dead_code)]
mod bracket;

use std::collections::HashMap;
use std::io::{self, BufRead, Write};

/// A Laurent polynomial in t: the lowest power and the coefficients from there upwards.
#[derive(Clone, PartialEq, Debug)]
struct Laurent {
    low: i32,
    c: Vec<i64>,
}

impl Laurent {
    /// self + factor * other * t^shift
    fn add(&self, other: &Laurent, shift: i32, factor: i64) -> Laurent {
        let low = self.low.min(other.low + shift);
        let high = (self.low + self.c.len() as i32).max(other.low + shift + other.c.len() as i32);
        let mut c = vec![0i64; (high - low) as usize];
        for (k, v) in self.c.iter().enumerate() {
            c[(self.low - low) as usize + k] += v;
        }
        for (k, v) in other.c.iter().enumerate() {
            c[(other.low + shift - low) as usize + k] += factor * v;
        }
        Laurent { low, c }
    }
}

/// Turn a bracket, given as (power of A, coefficient) terms, into the Jones polynomial of
/// a diagram with the given writhe. Same rule as bracket::jones_from_signature.
fn jones_from_terms(terms: &[(i32, i64)], writhe: i32) -> Option<Laurent> {
    let sign: i64 = if writhe % 2 == 0 { 1 } else { -1 };
    let mut found: Vec<(i32, i64)> = Vec::new();
    for &(power, value) in terms {
        if value == 0 {
            continue;
        }
        let power_of_a = power + 3 * writhe;
        if power_of_a % 4 != 0 {
            return None;
        }
        found.push((power_of_a / 4, sign * value));
    }
    let low = found.iter().map(|t| t.0).min()?;
    let high = found.iter().map(|t| t.0).max()?;
    let mut c = vec![0i64; (high - low + 1) as usize];
    for (power, value) in found {
        c[(power - low) as usize] += value;
    }
    Some(Laurent { low, c })
}

/// The terms of weight_a * A * first + weight_b / A * second, as (power of A, coefficient).
fn combine(first: &bracket::Poly, shift_first: i32, second: &bracket::Poly, shift_second: i32) -> Vec<(i32, i64)> {
    let mut cells: HashMap<i32, i64> = HashMap::new();
    for (poly, shift) in [(first, shift_first), (second, shift_second)] {
        if poly.low > poly.high {
            continue;
        }
        for cell in poly.low..=poly.high {
            *cells.entry(cell as i32 - bracket::OFFSET + shift).or_insert(0) += poly.cells[cell];
        }
    }
    cells.into_iter().collect()
}

/// The bracket of the knot with one crossing exchanged, as (power of A, coefficient), from
/// the bracket of the whole diagram and the bracket with that crossing opened the "A" way.
/// The whole bracket is A * open_a + open_b / A, so open_b = A * whole - A^2 * open_a, and
/// the exchanged knot has bracket open_a / A + A * open_b = open_a / A + A^2 * whole -
/// A^3 * open_a. This saves computing open_b, which halves the work per crossing.
fn exchanged_terms(open_a: &bracket::Poly, whole: &bracket::Poly) -> Vec<(i32, i64)> {
    let mut cells: HashMap<i32, i64> = HashMap::new();
    for (poly, shift, factor) in [(open_a, -1, 1i64), (whole, 2, 1), (open_a, 3, -1)] {
        if poly.low > poly.high {
            continue;
        }
        for cell in poly.low..=poly.high {
            *cells.entry(cell as i32 - bracket::OFFSET + shift).or_insert(0) += factor * poly.cells[cell];
        }
    }
    cells.into_iter().collect()
}

/// The coefficients of a polynomial modulo m with zeros at both ends removed, and the
/// power of the first one. None if the polynomial is 0 modulo m.
fn trimmed(poly: &Laurent, m: i64) -> Option<(i32, Vec<i64>)> {
    let values: Vec<i64> = poly.c.iter().map(|v| v.rem_euclid(m)).collect();
    let first = values.iter().position(|&v| v != 0)?;
    let last = values.iter().rposition(|&v| v != 0).unwrap();
    Some((poly.low + first as i32, values[first..=last].to_vec()))
}

/// The j with D s^j = target modulo m, where s = t^step: Some(None) for "every j" (both
/// sides 0), Some(Some(j)) for one j, None for no j.
fn solve(d: &Laurent, target: &Laurent, step: i32, m: i64) -> Option<Option<i32>> {
    match (trimmed(d, m), trimmed(target, m)) {
        (None, None) => Some(None),
        (Some((low_d, values_d)), Some((low_t, values_t))) => {
            if values_d == values_t && (low_t - low_d) % step == 0 {
                Some(Some((low_t - low_d) / step))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 4 {
        eprintln!("usage: row-all-lengths E MODULI TERM_MODULI < knots.csv > hits.csv");
        std::process::exit(2);
    }
    let e: i32 = args[1].parse().expect("E must be 1 or -1");
    let list = |text: &str| -> Vec<i64> {
        if text == "-" { Vec::new() } else { text.split(',').map(|x| x.parse().expect("a modulus must be a number")).collect() }
    };
    let moduli = list(&args[2]);
    let term_moduli = list(&args[3]);
    let (mut knots, mut crossings_done, mut skipped, mut written) = (0u64, 0u64, 0u64, 0u64);
    let stdout = io::stdout();
    let mut out = stdout.lock();
    for line in io::stdin().lock().lines() {
        let line = line.expect("cannot read the input");
        let mut fields = line.split(',');
        let (name, signature) = match (fields.next(), fields.next()) {
            (Some(name), Some(signature)) => (name, signature),
            _ => continue,
        };
        let diagram = match bracket::decode(signature) {
            Some(diagram) => diagram,
            None => continue,
        };
        let table = match bracket::jones_from_signature(signature) {
            Some(jones) => Laurent { low: jones.lowest_power, c: jones.coefficients },
            None => continue,
        };
        let whole = match bracket::kauffman_bracket(&diagram, &[]) {
            Some(poly) => poly,
            None => continue,
        };
        knots += 1;
        for crossing in 0..diagram.crossings.len() {
            let open_a = match bracket::kauffman_bracket(&diagram, &[(crossing, true)]) {
                Some(poly) => poly,
                None => continue,
            };
            let sign = diagram.signs[crossing];
            let v0 = match jones_from_terms(&exchanged_terms(&open_a, &whole), diagram.writhe - 2 * sign) {
                Some(poly) => poly,
                None => continue,
            };
            crossings_done += 1;
            let step = 2 * e * sign;
            let d = table.add(&v0, 0, -1);
            // base = D - (s - 1) V(K(0)); adding (s - 1) t^k gives the right side for the
            // question "is V(K(j)) = t^k modulo m", and k = 0 is the question "is it 1".
            let base = d.add(&v0, step, -1).add(&v0, 0, 1);
            let one = Laurent { low: 0, c: vec![1] };
            // A quick test that throws out almost every (k, m) before any polynomial is
            // built: D s^j is D moved along, so it has as many coefficients that are not
            // 0 modulo m as D has. The target differs from `base` in two places only, so
            // its count follows from the count for `base` and those two coefficients.
            let count_nonzero = |poly: &Laurent, m: i64| poly.c.iter().filter(|&&v| v % m != 0).count() as i64;
            let coefficient = |poly: &Laurent, power: i32| -> i64 {
                let index = power - poly.low;
                if index < 0 || index as usize >= poly.c.len() { 0 } else { poly.c[index as usize] }
            };
            let mut counts: Vec<(i64, i64, i64)> = Vec::new();
            for &m in moduli.iter().chain(term_moduli.iter()) {
                if !counts.iter().any(|c| c.0 == m) {
                    counts.push((m, count_nonzero(&d, m), count_nonzero(&base, m)));
                }
            }
            for k in -80..=80i32 {
                let list_here = if k == 0 { &moduli } else { &term_moduli };
                let up = coefficient(&base, k + step);
                let down = coefficient(&base, k);
                let mut target: Option<Laurent> = None;
                for &m in list_here.iter() {
                    let &(_, in_d, in_base) = counts.iter().find(|c| c.0 == m).unwrap();
                    let in_target = in_base - (up % m != 0) as i64 - (down % m != 0) as i64
                        + ((up + 1) % m != 0) as i64 + ((down - 1) % m != 0) as i64;
                    if in_target != in_d {
                        continue;
                    }
                    let target = target.get_or_insert_with(|| base.add(&one, k + step, 1).add(&one, k, -1));
                    let j = match solve(&d, target, step, m) {
                        Some(j) => j,
                        None => continue,
                    };
                    // Leave out what is already known: the table knot itself (j = 1) and
                    // the exchanged knot (j = 0) when that has Jones polynomial 1.
                    let v0_is_one = v0.c.iter().filter(|&&v| v != 0).count() == 1 && v0.low + v0.c.iter().position(|&v| v != 0).unwrap() as i32 == 0;
                    if j == Some(1) || (j == Some(0) && k == 0 && v0_is_one) {
                        skipped += 1;
                        continue;
                    }
                    // Exact: the same equation over the whole numbers (a modulus larger
                    // than every coefficient gives that).
                    let exact = solve(&d, target, step, i64::MAX / 4) == Some(j) && j.is_some();
                    let kind = if k == 0 { "one".to_string() } else { format!("term:{}", k) };
                    let j_text = match j { Some(j) => j.to_string(), None => "every".to_string() };
                    writeln!(out, "{},{},{},{},{},{}", name, crossing, j_text, m, kind, if exact { "exact" } else { "" }).unwrap();
                    written += 1;
                }
            }
        }
    }
    eprintln!("{} knots, {} crossings, {} hits written, {} known cases left out", knots, crossings_done, written, skipped);
}
