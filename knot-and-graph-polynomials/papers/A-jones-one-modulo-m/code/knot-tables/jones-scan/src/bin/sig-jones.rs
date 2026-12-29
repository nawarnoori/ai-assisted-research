// Paper A uses this for the computation of Jones polynomials from knot signatures and the searches built on it. How to run it: see README.md of the paper folder.
//! Print the Jones polynomial of knots given by knot signatures, for up to 64 crossings.
//!
//!     sig-jones < knots.csv
//!
//! Each input line is `name,knot_sig`. For each the program writes
//!     name,g,lowest power|coefficients
//! where g is the largest number dividing every coefficient of (Jones polynomial - 1).
//! It is a second opinion on polynomials that Regina computed: it shares no code with
//! Regina apart from the reading of the signature.

#[path = "../bracket_wide.rs"]
#[allow(dead_code)]
mod bracket;

use std::io::{self, BufRead};

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.expect("cannot read the input");
        let mut fields = line.split(',');
        let (name, signature) = match (fields.next(), fields.next()) {
            (Some(name), Some(signature)) => (name, signature),
            _ => continue,
        };
        match bracket::jones_from_signature(signature) {
            Some(jones) => {
                let mut g = 0;
                for (place, &coefficient) in jones.coefficients.iter().enumerate() {
                    let is_constant = jones.lowest_power + place as i32 == 0;
                    g = gcd(g, if is_constant { coefficient - 1 } else { coefficient });
                }
                let text: Vec<String> = jones.coefficients.iter().map(|c| c.to_string()).collect();
                println!("{},{},{}|{}", name, g, jones.lowest_power, text.join(" "));
            }
            None => println!("{},could not be read", name),
        }
    }
}
