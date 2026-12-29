// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Rational tangles and their bracket pairs, shared by twisted-scan and site-scan.
//!
//! A rational tangle is made from one crossing by twisting two neighbouring ends around
//! each other, again and again. In the skein module of tangles with four ends it is
//! f * P + g * Q, where P and Q are the two tangles without crossings; (f, g) is its
//! bracket pair.

/// A polynomial in A with few terms: (power, coefficient) pairs, sorted by power.
pub type Small = Vec<(i32, i64)>;

/// first * A^shift_first * sign_first + second * A^shift_second * sign_second.
pub fn combine(first: &Small, shift_first: i32, sign_first: i64, second: &Small, shift_second: i32, sign_second: i64) -> Small {
    let mut terms: std::collections::BTreeMap<i32, i64> = std::collections::BTreeMap::new();
    for &(power, value) in first {
        *terms.entry(power + shift_first).or_insert(0) += sign_first * value;
    }
    for &(power, value) in second {
        *terms.entry(power + shift_second).or_insert(0) += sign_second * value;
    }
    terms.into_iter().filter(|item| item.1 != 0).collect()
}

/// A rational tangle: the word of twists that makes it from one crossing, and its bracket
/// pair (f, g), which multiplies the two ways (a, b) of opening the crossing it replaces.
pub struct Rational {
    pub word: String,
    pub f: Small,
    pub g: Small,
}

/// Every rational tangle reachable from a single crossing by at most `depth` twists, each
/// once. Adding a crossing sideways turns (f, g) into (A f, f / A - g / A^3) or the same
/// with A and 1 / A exchanged; adding one above does the same with f and g exchanged.
pub fn rational_tangles(depth: usize) -> Vec<Rational> {
    let empty: Small = Vec::new();
    let start = Rational { word: String::new(), f: vec![(1, 1)], g: vec![(-1, 1)] };
    let key = |f: &Small, g: &Small| -> (Small, Small) {
        // The same tangle can appear multiplied by plus or minus a power of A.
        let lowest = f.iter().chain(g.iter()).map(|item| item.0).min().unwrap_or(0);
        let sign = f.iter().chain(g.iter()).find(|item| item.0 == lowest).map(|item| item.1.signum()).unwrap_or(1);
        let scale = |poly: &Small| poly.iter().map(|&(power, value)| (power - lowest, sign * value)).collect();
        (scale(f), scale(g))
    };
    let mut seen = std::collections::HashSet::new();
    seen.insert(key(&start.f, &start.g));
    let mut found: Vec<Rational> = Vec::new();
    let mut layer = vec![start];
    for _ in 0..depth {
        let mut next = Vec::new();
        for tangle in &layer {
            for (letter, sideways, e) in [('H', true, 1), ('h', true, -1), ('V', false, 1), ('v', false, -1)] {
                let (f, g) = (&tangle.f, &tangle.g);
                let (new_f, new_g) = if sideways {
                    (combine(f, e, 1, &empty, 0, 1), combine(f, -e, 1, g, -3 * e, -1))
                } else {
                    (combine(g, e, 1, f, 3 * e, -1), combine(g, -e, 1, &empty, 0, 1))
                };
                if seen.insert(key(&new_f, &new_g)) {
                    let mut word = tangle.word.clone();
                    word.push(letter);
                    found.push(Rational { word: word.clone(), f: new_f.clone(), g: new_g.clone() });
                    next.push(Rational { word, f: new_f, g: new_g });
                }
            }
        }
        layer = next;
    }
    found
}

