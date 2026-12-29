//! The Jones polynomial as a value, and the small helpers that the project uses again and again.

use std::fmt;

/// A polynomial in t and 1/t, times t^(1/2) when the link has an even number of components.
///
/// The coefficient of t^(low2/2 + i) is `coefficients[i]`. The first and the last coefficient are
/// not zero. The zero polynomial, which occurs only after reduction modulo m, has no coefficients.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Jones {
    /// Twice the lowest power of t, so that half powers can be written down.
    pub low2: i32,
    pub coefficients: Vec<i128>,
}

pub fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Jones {
    /// Build a polynomial and drop the zeros at both ends.
    pub fn new(low2: i32, coefficients: Vec<i128>) -> Jones {
        let Some(first) = coefficients.iter().position(|&c| c != 0) else {
            return Jones { low2: 0, coefficients: Vec::new() };
        };
        let last = coefficients.iter().rposition(|&c| c != 0).unwrap();
        Jones { low2: low2 + 2 * first as i32, coefficients: coefficients[first..=last].to_vec() }
    }

    /// The polynomial 1.
    pub fn one() -> Jones {
        Jones { low2: 0, coefficients: vec![1] }
    }

    /// Highest power minus lowest power.
    pub fn span(&self) -> usize {
        self.coefficients.len().saturating_sub(1)
    }

    /// Every coefficient replaced by its remainder from 0 to m - 1.
    pub fn reduce(&self, m: u32) -> Jones {
        Jones::new(self.low2, self.coefficients.iter().map(|c| c.rem_euclid(m as i128)).collect())
    }

    /// Is every coefficient of V - 1 divisible by m?
    pub fn is_one_mod(&self, m: u32) -> bool {
        let g = self.gcd_of_v_minus_one();
        g % m as i128 == 0
    }

    /// The largest number that divides every coefficient of V - 1. It is 0 when V = 1. So V is 1
    /// modulo m exactly when m divides this number.
    pub fn gcd_of_v_minus_one(&self) -> i128 {
        let mut g = 0;
        let mut has_constant = false;
        for (i, &c) in self.coefficients.iter().enumerate() {
            let constant = self.low2 + 2 * i as i32 == 0;
            has_constant |= constant;
            g = gcd(g, if constant { c - 1 } else { c });
        }
        if has_constant { g } else { 1 }
    }

    /// Is V equal to t^k or -t^k modulo m? Returns the sign and 2k. For m = 2 the sign is 1.
    pub fn unit_mod(&self, m: u32) -> Option<(i32, i32)> {
        let r = self.reduce(m);
        match r.coefficients[..] {
            [1] => Some((1, r.low2)),
            [c] if c == m as i128 - 1 => Some((-1, r.low2)),
            _ => None,
        }
    }

    /// Multiply by sign * t^(twice_k / 2).
    pub fn times_unit(&self, sign: i32, twice_k: i32) -> Jones {
        assert!(sign == 1 || sign == -1);
        let coefficients = self.coefficients.iter().map(|&c| c * sign as i128).collect();
        Jones { low2: self.low2 + twice_k, coefficients }
    }

    /// The polynomial of the mirror image: t is replaced by 1/t.
    pub fn mirror(&self) -> Jones {
        let high2 = self.low2 + 2 * self.span() as i32;
        Jones { low2: -high2, coefficients: self.coefficients.iter().rev().copied().collect() }
    }

    /// The first `count` numbers c_0, c_1, ... in V = t^(low2/2) * (c_0 + c_1 x + c_2 x^2 + ...),
    /// where x = t + 1 and low2/2 is the lowest power of V. Returns None if a number is too large.
    pub fn expansion_at_minus_one(&self, count: usize) -> Option<Vec<i128>> {
        // Dividing by x again and again leaves the remainders c_0, c_1, ...
        let mut rest = self.coefficients.clone();
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            for i in (0..rest.len().saturating_sub(1)).rev() {
                rest[i] = rest[i].checked_sub(rest[i + 1])?;
            }
            out.push(if rest.is_empty() { 0 } else { rest.remove(0) });
        }
        Some(out)
    }

    /// The number d with |V(e^(i pi/3))|^2 = 3^d. By the theorem of Lickorish and Millett, d is the
    /// dimension of the first homology, modulo 3, of the double branched cover. Returns None if the
    /// value is not a power of 3 (so this is not the Jones polynomial of a link) or is too large.
    pub fn lickorish_millett_d(&self) -> Option<u32> {
        // Write the value as a + b z with z = e^(i pi/3) and z^2 = z - 1.
        let (mut a, mut b) = (0i128, 0i128);
        for &c in self.coefficients.iter().rev() {
            (a, b) = (c.checked_sub(b)?, a.checked_add(b)?);
        }
        let square = |x: i128, y: i128| x.checked_mul(y);
        let mut size = square(a, a)?.checked_add(square(a, b)?)?.checked_add(square(b, b)?)?;
        let mut d = 0;
        while size > 0 && size % 3 == 0 {
            size /= 3;
            d += 1;
        }
        (size == 1).then_some(d)
    }

    /// The short form of the project's tables: lowest power, a bar, and the coefficients.
    pub fn table_form(&self) -> String {
        let list: Vec<String> = self.coefficients.iter().map(|c| c.to_string()).collect();
        let low = if self.low2 % 2 == 0 { (self.low2 / 2).to_string() } else { format!("{}/2", self.low2) };
        format!("{}|{}", low, list.join(" "))
    }
}

/// Writes the polynomial in the usual way, for example `t + t^3 - t^4`.
impl fmt::Display for Jones {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let mut first = true;
        for (i, &c) in self.coefficients.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let sign = match (first, c < 0) {
                (true, true) => "-",
                (true, false) => "",
                (false, true) => " - ",
                (false, false) => " + ",
            };
            first = false;
            let power2 = self.low2 + 2 * i as i32;
            let power = match (power2, power2 % 2 == 0) {
                (0, _) => String::new(),
                (2, _) => "t".into(),
                (p, true) => format!("t^{}", p / 2),
                (p, false) => format!("t^({}/2)", p),
            };
            let size = c.unsigned_abs();
            match (size, power.is_empty()) {
                (_, true) => write!(f, "{sign}{size}")?,
                (1, false) => write!(f, "{sign}{power}")?,
                (_, false) => write!(f, "{sign}{size}{power}")?,
            }
        }
        if first { write!(f, "0") } else { Ok(()) }
    }
}
