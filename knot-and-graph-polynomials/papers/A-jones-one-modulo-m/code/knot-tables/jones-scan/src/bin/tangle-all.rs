// Paper A uses this for test (b), the replacement of a crossing by rational tangles. How to run it: see README.md of the paper folder.
//! For every crossing of every input knot, test every rational tangle of a list of
//! families at once: does putting the tangle in place of the crossing give a knot whose
//! bracket is a single term modulo p (for p >= 5: Jones polynomial t^j modulo p)?
//!
//!     tangle-all FAMILIES.txt PRIMES [--exact] < knots.csv > hits.csv
//!
//! FAMILIES.txt is written by knot-tables/tangle-all/families.py. Each family is
//! B(n) = r . W . M^n . u for all integers n, where r = (P_F, P_E) are the brackets of the
//! knot with the crossing opened the two ways, M is the twist matrix of the free side and
//! W, u are fixed. The method and the bound N on the n that need testing are explained in
//! knot-tables/tangle-all/reference.py, which is the slow exact version of this program;
//! the two write the same lines in the same order.
//!
//! The speed comes from testing every n first at three points tau of the field with p^4
//! elements: a single term c A^k must take a value in the small group {+-tau^k}. Only the
//! n that pass at all three points are checked exactly (modulo p, then over the integers).
//!
//! Output lines: `name,crossing,p,family,n,c,k,exact` (see reference.py). With --exact the
//! lines whose bracket is exactly +-A^k are written too; otherwise they are only counted.

#[path = "../bracket_wide.rs"]
#[allow(dead_code)]
mod bracket;

use std::io::{self, BufRead, Write};

const NMAX: i32 = 150;
const ZERO: u32 = u32::MAX;

// ---------------------------------------------------------------------------------------
// Laurent polynomials with integer coefficients.

#[derive(Clone, Debug, PartialEq)]
struct P {
    low: i32,
    c: Vec<i128>,
}

impl P {
    fn zero() -> P {
        P { low: 0, c: Vec::new() }
    }
    fn mono(power: i32, value: i128) -> P {
        P { low: power, c: vec![value] }
    }
    fn is_zero(&self) -> bool {
        self.c.iter().all(|&v| v == 0)
    }
    fn trimmed(mut self) -> P {
        while let Some(&0) = self.c.last() {
            self.c.pop();
        }
        let first = self.c.iter().position(|&v| v != 0);
        match first {
            None => P::zero(),
            Some(f) => {
                self.c.drain(..f);
                self.low += f as i32;
                self
            }
        }
    }
    fn add(&self, other: &P) -> P {
        if self.c.is_empty() {
            return other.clone();
        }
        if other.c.is_empty() {
            return self.clone();
        }
        let low = self.low.min(other.low);
        let high = (self.low + self.c.len() as i32).max(other.low + other.c.len() as i32);
        let mut c = vec![0i128; (high - low) as usize];
        for (k, v) in self.c.iter().enumerate() {
            c[(self.low - low) as usize + k] += v;
        }
        for (k, v) in other.c.iter().enumerate() {
            c[(other.low - low) as usize + k] += v;
        }
        P { low, c }.trimmed()
    }
    fn mul(&self, other: &P) -> P {
        if self.c.is_empty() || other.c.is_empty() {
            return P::zero();
        }
        let mut c = vec![0i128; self.c.len() + other.c.len() - 1];
        for (i, a) in self.c.iter().enumerate() {
            if *a == 0 {
                continue;
            }
            for (j, b) in other.c.iter().enumerate() {
                c[i + j] += a * b;
            }
        }
        P { low: self.low + other.low, c }.trimmed()
    }
    fn modp(&self, p: i128) -> P {
        P { low: self.low, c: self.c.iter().map(|v| v.rem_euclid(p)).collect() }.trimmed()
    }
    fn range(&self) -> Option<(i32, i32)> {
        if self.c.is_empty() {
            None
        } else {
            Some((self.low, self.low + self.c.len() as i32 - 1))
        }
    }
    fn parse(text: &str) -> P {
        if text == "0" {
            return P::zero();
        }
        let (low, rest) = text.split_once(':').expect("polynomial without ':'");
        let c = rest.split(',').map(|x| x.parse::<i128>().expect("bad coefficient")).collect();
        P { low: low.parse().expect("bad power"), c }.trimmed()
    }
    fn from_bracket(poly: &bracket::Poly) -> P {
        if poly.low > poly.high {
            return P::zero();
        }
        P {
            low: poly.low as i32 - bracket::OFFSET,
            c: poly.cells[poly.low..=poly.high].iter().map(|&v| v as i128).collect(),
        }
        .trimmed()
    }
}

type Vec2 = [P; 2];
type Mat2 = [[P; 2]; 2];

fn twist(side: u8, sign: i32) -> Mat2 {
    // H = [[A, 0], [A^-1, -A^-3]], V = [[-A^3, A], [0, A^-1]], and the inverses.
    match (side, sign > 0) {
        (b'h', true) => [[P::mono(1, 1), P::zero()], [P::mono(-1, 1), P::mono(-3, -1)]],
        (b'h', false) => [[P::mono(-1, 1), P::zero()], [P::mono(1, 1), P::mono(3, -1)]],
        (_, true) => [[P::mono(3, -1), P::mono(1, 1)], [P::zero(), P::mono(-1, 1)]],
        (_, false) => [[P::mono(-3, -1), P::mono(-1, 1)], [P::zero(), P::mono(1, 1)]],
    }
}

fn matvec(m: &Mat2, v: &Vec2) -> Vec2 {
    [m[0][0].mul(&v[0]).add(&m[0][1].mul(&v[1])), m[1][0].mul(&v[0]).add(&m[1][1].mul(&v[1]))]
}

fn row_times(r: &Vec2, w: &Mat2) -> Vec2 {
    [r[0].mul(&w[0][0]).add(&r[1].mul(&w[1][0])), r[0].mul(&w[0][1]).add(&r[1].mul(&w[1][1]))]
}

fn dot(r: &Vec2, v: &Vec2) -> P {
    r[0].mul(&v[0]).add(&r[1].mul(&v[1]))
}

/// M^n u, exactly, reduced modulo p after every step when p > 0.
fn power_times(side: u8, u: &Vec2, n: i32, p: i128) -> Vec2 {
    let m = twist(side, if n >= 0 { 1 } else { -1 });
    let mut v = u.clone();
    for _ in 0..n.abs() {
        v = matvec(&m, &v);
        if p > 0 {
            v = [v[0].modp(p), v[1].modp(p)];
        }
    }
    v
}

// ---------------------------------------------------------------------------------------
// The field with p^4 elements, with elements stored as discrete logarithms.

struct Field {
    q1: u32,            // q - 1
    log: Vec<u32>,      // log[code]
    zech: Vec<u32>,     // zech[i] = log(1 + x^i), ZERO if that is 0
}

impl Field {
    fn new(p: u32) -> Field {
        let q = p.pow(4);
        let q1 = q - 1;
        // Multiply a code by x modulo the monic quartic x^4 - (f0 + f1 x + f2 x^2 + f3 x^3).
        let times_x = |code: u32, f: &[u32; 4]| -> u32 {
            let d = [code % p, code / p % p, code / (p * p) % p, code / (p * p * p) % p];
            let top = d[3];
            let n = [(f[0] * top) % p, (d[0] + f[1] * top) % p, (d[1] + f[2] * top) % p, (d[2] + f[3] * top) % p];
            n[0] + p * n[1] + p * p * n[2] + p * p * p * n[3]
        };
        for f_code in 0..q {
            let f = [f_code % p, f_code / p % p, f_code / (p * p) % p, f_code / (p * p * p) % p];
            if f[0] == 0 {
                continue;
            }
            let mut exp = vec![0u32; q1 as usize];
            let mut code = 1u32;
            let mut ok = true;
            for i in 0..q1 {
                if i > 0 && code == 1 {
                    ok = false;
                    break;
                }
                exp[i as usize] = code;
                code = times_x(code, &f);
            }
            if !ok || code != 1 {
                continue;
            }
            let mut log = vec![ZERO; q as usize];
            for (i, &c) in exp.iter().enumerate() {
                log[c as usize] = i as u32;
            }
            // 1 + x^i: add 1 to the lowest digit.
            let zech = exp
                .iter()
                .map(|&c| {
                    let sum = (c - c % p) + (c % p + 1) % p;
                    log[sum as usize]
                })
                .collect();
            return Field { q1, log, zech };
        }
        panic!("no primitive quartic found");
    }
    #[inline]
    fn mul(&self, a: u32, b: u32) -> u32 {
        if a == ZERO || b == ZERO {
            ZERO
        } else {
            let s = a + b;
            if s >= self.q1 { s - self.q1 } else { s }
        }
    }
    #[inline]
    fn add(&self, a: u32, b: u32) -> u32 {
        if a == ZERO {
            return b;
        }
        if b == ZERO {
            return a;
        }
        let d = if b >= a { b - a } else { b + self.q1 - a };
        let z = self.zech[d as usize];
        if z == ZERO { ZERO } else { self.mul(a, z) }
    }
    /// Value of a polynomial (integer coefficients, reduced modulo p) at x^e.
    fn eval(&self, poly: &P, e: u32, p: i128) -> u32 {
        let mut total = ZERO;
        for (k, &v) in poly.c.iter().enumerate() {
            let c = v.rem_euclid(p) as u32;
            if c == 0 {
                continue;
            }
            let power = (poly.low as i64 + k as i64) * e as i64;
            let power = power.rem_euclid(self.q1 as i64) as u32;
            total = self.add(total, self.mul(self.log[c as usize], power));
        }
        total
    }
}

/// One evaluation point x^e and the set of logarithms of +-tau^k.
struct Point {
    e: u32,
    single: Vec<bool>,
}

fn points(field: &Field, p: u32) -> Vec<Point> {
    // A knot's bracket at tau is +-tau^(-3w) V(t) with t = tau^-4, and V(t) lies in the
    // field generated by t. If that field is small (t of order 1, 2, 3, 4, 6, 8, 12, 24,
    // all of which lie in the field with p^2 elements) the value falls in the group
    // {+-tau^k} far too often, or always. So t must have an order that does not divide
    // p^2 - 1. For p = 5 the points are tau, tau^2, tau^4 with tau of order 13 (the group
    // {+-tau^k} has 26 of the 624 non-zero elements; the three points are not images of
    // each other under x -> x^5, so they are three different tests). For p = 7 they are
    // an element of order 5 (10 of 2400) and two elements of order 25 that are not images
    // of each other under x -> x^7 (50 of 2400).
    let list: &[(u32, u32)] = if p == 5 {
        &[(13, 1), (13, 2), (13, 4)]
    } else if p == 7 {
        &[(5, 1), (25, 1), (25, 2)]
    } else {
        panic!("only the primes 5 and 7 have evaluation points chosen")
    };
    list.iter()
        .map(|&(order, power)| {
            let e = field.q1 / order * power;
            let mut single = vec![false; field.q1 as usize];
            for k in 0..field.q1 {
                let value = ((k as u64 * e as u64) % field.q1 as u64) as u32;
                single[value as usize] = true;
                single[((value + field.q1 / 2) % field.q1) as usize] = true;
            }
            Point { e, single }
        })
        .collect()
}

// ---------------------------------------------------------------------------------------

struct Family {
    index: usize,
    side: u8,
    u: Vec2,
    w: Mat2,
    identity: bool,
}

/// Values at one point that do not depend on the knot.
struct FamilyAtPrime {
    w_ranges: [[Option<(i32, i32)>; 2]; 2],
    u_ranges: [Option<(i32, i32)>; 2],
    mu_ranges: [Option<(i32, i32)>; 2],
    w_values: Vec<[[u32; 2]; 2]>,              // per point
    v_values: Vec<Vec<[u32; 2]>>,              // per point, index n + NMAX + 1
}

fn read_families(path: &str) -> Vec<Family> {
    let text = std::fs::read_to_string(path).expect("cannot read the families file");
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|line| {
            let f: Vec<&str> = line.split(';').collect();
            let u: Vec<P> = f[4].split('|').map(P::parse).collect();
            let w: Vec<P> = f[5].split('|').map(P::parse).collect();
            let identity = w[0] == P::mono(0, 1) && w[1].is_zero() && w[2].is_zero() && w[3] == P::mono(0, 1);
            Family {
                index: f[0].parse().unwrap(),
                side: f[2].as_bytes()[0],
                u: [u[0].clone(), u[1].clone()],
                w: [[w[0].clone(), w[1].clone()], [w[2].clone(), w[3].clone()]],
                identity,
            }
        })
        .collect()
}

fn prepare(fam: &Family, field: &Field, pts: &[Point], p: i128) -> FamilyAtPrime {
    let up = [fam.u[0].modp(p), fam.u[1].modp(p)];
    let mu = power_times(fam.side, &up, 1, p);
    let wp: Vec<Vec<P>> = fam.w.iter().map(|row| row.iter().map(|x| x.modp(p)).collect()).collect();
    let mut w_values = Vec::new();
    let mut v_values = Vec::new();
    for pt in pts {
        w_values.push([
            [field.eval(&wp[0][0], pt.e, p), field.eval(&wp[0][1], pt.e, p)],
            [field.eval(&wp[1][0], pt.e, p), field.eval(&wp[1][1], pt.e, p)],
        ]);
        // M^n u at the point for n = -NMAX-1 .. NMAX+1, by stepping with M(tau) and its inverse.
        let step = |sign: i32| -> [[u32; 2]; 2] {
            let m = twist(fam.side, sign);
            [
                [field.eval(&m[0][0], pt.e, p), field.eval(&m[0][1], pt.e, p)],
                [field.eval(&m[1][0], pt.e, p), field.eval(&m[1][1], pt.e, p)],
            ]
        };
        let apply = |m: &[[u32; 2]; 2], v: [u32; 2]| -> [u32; 2] {
            [field.add(field.mul(m[0][0], v[0]), field.mul(m[0][1], v[1])), field.add(field.mul(m[1][0], v[0]), field.mul(m[1][1], v[1]))]
        };
        let size = (2 * NMAX + 3) as usize;
        let mut values = vec![[ZERO; 2]; size];
        let centre = (NMAX + 1) as usize;
        values[centre] = [field.eval(&up[0], pt.e, p), field.eval(&up[1], pt.e, p)];
        let (forward, backward) = (step(1), step(-1));
        for k in 1..=(NMAX + 1) as usize {
            values[centre + k] = apply(&forward, values[centre + k - 1]);
            values[centre - k] = apply(&backward, values[centre - k + 1]);
        }
        v_values.push(values);
    }
    FamilyAtPrime {
        w_ranges: [[wp[0][0].range(), wp[0][1].range()], [wp[1][0].range(), wp[1][1].range()]],
        u_ranges: [up[0].range(), up[1].range()],
        mu_ranges: [mu[0].range(), mu[1].range()],
        w_values,
        v_values,
    }
}

fn union(a: Option<(i32, i32)>, b: Option<(i32, i32)>) -> Option<(i32, i32)> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(a), Some(b)) => Some((a.0.min(b.0), a.1.max(b.1))),
    }
}

fn plus(a: Option<(i32, i32)>, b: Option<(i32, i32)>) -> Option<(i32, i32)> {
    match (a, b) {
        (Some(a), Some(b)) => Some((a.0 + b.0, a.1 + b.1)),
        _ => None,
    }
}

fn shifted(a: Option<(i32, i32)>, s: i32) -> Option<(i32, i32)> {
    a.map(|a| (a.0 + s, a.1 + s))
}

/// The bound N of reference.py, or None when B(n) is 0 for every n.
fn bound(rho: [Option<(i32, i32)>; 2], u: [Option<(i32, i32)>; 2], mu: [Option<(i32, i32)>; 2], side: u8) -> Option<i32> {
    let b0 = union(plus(rho[0], u[0]), plus(rho[1], u[1]));
    let b1 = union(plus(rho[0], mu[0]), plus(rho[1], mu[1]));
    if b0.is_none() && b1.is_none() {
        return None;
    }
    let (lam, muv) = if side == b'h' { (1, -3) } else { (3, -1) };
    let whole = union(b1, union(shifted(b0, lam.min(muv)), shifted(b0, lam.max(muv)))).unwrap();
    let width = whole.1 - whole.0;
    Some((width + 4).div_euclid(4) + 1)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: tangle-all FAMILIES.txt PRIMES [--exact] < knots.csv > hits.csv");
        std::process::exit(2);
    }
    let families = read_families(&args[1]);
    let primes: Vec<u32> = args[2].split(',').map(|x| x.parse().expect("bad prime")).collect();
    let write_exact = args.iter().any(|a| a == "--exact");

    struct PrimeData {
        p: u32,
        field: Field,
        pts: Vec<Point>,
        fams: Vec<FamilyAtPrime>,
    }
    let data: Vec<PrimeData> = primes
        .iter()
        .map(|&p| {
            let field = Field::new(p);
            let pts = points(&field, p);
            let fams = families.iter().map(|f| prepare(f, &field, &pts, p as i128)).collect();
            PrimeData { p, field, pts, fams }
        })
        .collect();

    let mut tested = 0u64;
    let mut passed = [0u64; 8];
    let (mut knots, mut crossings_done, mut written, mut exact_count, mut too_wide, mut exact_checks) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in io::stdin().lock().lines() {
        let line = line.expect("cannot read the input");
        let mut fields = line.split(',');
        let (name, signature) = match (fields.next(), fields.next()) {
            (Some(a), Some(b)) => (a, b),
            _ => continue,
        };
        let diagram = match bracket::decode(signature) {
            Some(d) => d,
            None => continue,
        };
        let whole = match bracket::kauffman_bracket(&diagram, &[]) {
            Some(poly) => P::from_bracket(&poly),
            None => continue,
        };
        knots += 1;
        if knots % 100000 == 0 {
            eprintln!("progress: {} knots read, the last one {}", knots, name);
        }
        for crossing in 0..diagram.crossings.len() {
            let pf = match bracket::kauffman_bracket(&diagram, &[(crossing, true)]) {
                Some(poly) => P::from_bracket(&poly),
                None => continue,
            };
            // whole = A P_F + A^-1 P_E, so P_E = A whole - A^2 P_F.
            let pe = P::mono(1, 1).mul(&whole).add(&P::mono(2, -1).mul(&pf));
            let r_exact: Vec2 = [pf, pe];
            crossings_done += 1;
            for pd in &data {
                let p = pd.p as i128;
                let r: Vec2 = [r_exact[0].modp(p), r_exact[1].modp(p)];
                let r_ranges = [r[0].range(), r[1].range()];
                let r_values: Vec<[u32; 2]> = pd.pts.iter().map(|pt| [pd.field.eval(&r[0], pt.e, p), pd.field.eval(&r[1], pt.e, p)]).collect();
                let f = &pd.field;
                for (fam, fp) in families.iter().zip(&pd.fams) {
                    let rho_ranges = if fam.identity {
                        r_ranges
                    } else {
                        [
                            union(plus(r_ranges[0], fp.w_ranges[0][0]), plus(r_ranges[1], fp.w_ranges[1][0])),
                            union(plus(r_ranges[0], fp.w_ranges[0][1]), plus(r_ranges[1], fp.w_ranges[1][1])),
                        ]
                    };
                    let n_bound = match bound(rho_ranges, fp.u_ranges, fp.mu_ranges, fam.side) {
                        Some(n) => n,
                        None => continue,
                    };
                    if n_bound > NMAX {
                        too_wide += 1;
                        writeln!(out, "{},{},{},{},TOO-WIDE,{},0,", name, crossing, pd.p, fam.index, n_bound).unwrap();
                        continue;
                    }
                    let rho_values: Vec<[u32; 2]> = r_values
                        .iter()
                        .zip(&fp.w_values)
                        .map(|(rv, wv)| {
                            if fam.identity {
                                *rv
                            } else {
                                [f.add(f.mul(rv[0], wv[0][0]), f.mul(rv[1], wv[1][0])), f.add(f.mul(rv[0], wv[0][1]), f.mul(rv[1], wv[1][1]))]
                            }
                        })
                        .collect();
                    let mut rho_exact: Option<(Vec2, Vec2)> = None;
                    for n in -n_bound..=(n_bound + 1) {
                        let idx = (n + NMAX + 1) as usize;
                        let mut pass = true;
                        tested += 1;
                        for (k, pt) in pd.pts.iter().enumerate() {
                            let v = fp.v_values[k][idx];
                            let y = f.add(f.mul(rho_values[k][0], v[0]), f.mul(rho_values[k][1], v[1]));
                            if y == ZERO || !pt.single[y as usize] {
                                pass = false;
                                break;
                            }
                            passed[k] += 1;
                        }
                        if !pass {
                            continue;
                        }
                        exact_checks += 1;
                        let (rho_p, rho_z) = rho_exact.get_or_insert_with(|| {
                            let rz = if fam.identity { r_exact.clone() } else { row_times(&r_exact, &fam.w) };
                            ([rz[0].modp(p), rz[1].modp(p)], rz)
                        });
                        let up = [fam.u[0].modp(p), fam.u[1].modp(p)];
                        let value = dot(rho_p, &power_times(fam.side, &up, n, p)).modp(p);
                        // A knot needs +-A^k (V(1) = 1); other single terms come from links.
                        if value.c.len() != 1 || (value.c[0] != 1 && value.c[0] != p - 1) {
                            continue;
                        }
                        let (c, k) = (value.c[0], value.low);
                        let whole_value = dot(rho_z, &power_times(fam.side, &fam.u, n, 0));
                        let exact = whole_value.c.len() == 1 && whole_value.c[0].abs() == 1;
                        if exact {
                            exact_count += 1;
                            if !write_exact {
                                continue;
                            }
                        }
                        let n_text = if n == n_bound + 1 { format!("every>{}", n_bound) } else { n.to_string() };
                        writeln!(out, "{},{},{},{},{},{},{},{}", name, crossing, pd.p, fam.index, n_text, c, k, if exact { "exact" } else { "" }).unwrap();
                        written += 1;
                        if !exact {
                            // Hits are rare; flushing each one keeps it if the run is cut off.
                            out.flush().unwrap();
                        }
                    }
                }
            }
        }
    }
    out.flush().unwrap();
    eprintln!(
        "{} knots, {} crossings, {} lines written, {} exact cases, {} exact checks, {} families too wide; {} values of n tested, passing point 1, 2, 3: {:?}",
        knots, crossings_done, written, exact_count, exact_checks, too_wide, tested, &passed[..3]
    );
}
