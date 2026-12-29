//! Knot signatures and the Jones polynomial of small diagrams, for the second census check of Paper A.
//! Written by the first referee of Paper A (an AI agent) without use of the paper's programs, and shortened for this folder.
//! It supports Theorems 1.2 and 1.3, Table 2 and the exponents of Section 5. How to run it: see run.sh in this folder.

/// A knot diagram as passes along the knot: pass i has incoming arc i and outgoing arc i+1.
#[derive(Clone, Debug)]
pub struct Knot { pub n: usize, pub cr: Vec<usize>, pub over: Vec<bool>, pub sign: Vec<i32> }

pub fn val(c: u8) -> Option<usize> {
    Some(match c { b'a'..=b'z' => c - b'a', b'A'..=b'Z' => c - b'A' + 26, b'0'..=b'9' => c - b'0' + 52,
        b'+' => 62, b'-' => 63, _ => return None } as usize)
}

/// Signature: n, then the crossing met at each of the 2n passes, then 2n over/under bits, then 2n sign bits.
pub fn decode(s: &[u8]) -> Option<Knot> {
    let n = val(*s.first()?)?;
    let m = 2 * n;
    let b = (m + 5) / 6;
    if s.len() != 1 + m + 2 * b { return None; }
    let cr: Vec<usize> = s[1..1 + m].iter().map(|&c| val(c)).collect::<Option<_>>()?;
    let bit = |off: usize, i: usize| -> Option<bool> { Some(val(s[off + i / 6])? >> (i % 6) & 1 == 1) };
    let mut over = vec![false; m];
    let mut sign = vec![0i32; n];
    let mut seen = vec![0; n];
    for i in 0..m {
        let c = cr[i];
        if c >= n { return None; }
        over[i] = bit(1 + m, i)?;
        let g = if bit(1 + m + b, i)? { 1 } else { -1 };
        if seen[c] > 0 && sign[c] != g { return None; }
        sign[c] = g; seen[c] += 1;
    }
    for c in 0..n { if seen[c] != 2 { return None; } }
    let k = Knot { n, cr, over, sign };
    for (u, o) in k.passes() { if u == usize::MAX || o == usize::MAX { return None; } }
    Some(k)
}

impl Knot {
    /// for each crossing (under pass, over pass)
    pub fn passes(&self) -> Vec<(usize, usize)> {
        let mut r = vec![(usize::MAX, usize::MAX); self.n];
        for i in 0..2 * self.n { if self.over[i] { r[self.cr[i]].1 = i } else { r[self.cr[i]].0 = i } }
        r
    }
    /// planar diagram code, counterclockwise from the incoming lower arc
    pub fn pd(&self) -> Vec<[usize; 4]> {
        let m = 2 * self.n;
        self.passes().iter().enumerate().map(|(c, &(u, o))| {
            let (u2, o2) = ((u + 1) % m, (o + 1) % m);
            if self.sign[c] > 0 { [u, o2, u2, o] } else { [u, o, u2, o2] }
        }).collect()
    }
    pub fn writhe(&self) -> i32 { self.sign.iter().sum() }
}

/// order in which crossings are added, keeping the number of open ends small
fn order(pd: &[[usize; 4]]) -> Vec<usize> {
    let n = pd.len(); let mut open = vec![false; 2 * n]; let mut used = vec![false; n]; let mut r = Vec::with_capacity(n);
    for _ in 0..n {
        let mut best = (-1i32, 0);
        for c in 0..n { if !used[c] { let k = pd[c].iter().filter(|&&a| open[a]).count() as i32; if k > best.0 { best = (k, c) } } }
        let c = best.1; used[c] = true; r.push(c);
        for &a in &pd[c] { open[a] = !open[a] }
    }
    r
}

/// Jones polynomial of a diagram with at most 19 crossings. All steps are additions and shifts of coefficient lists, so
/// i32 arithmetic is exact as soon as the final coefficients fit, which `finish` tests by an exact division.
/// Returns coefficients of V in t from exponent lo.
pub fn jones_small(k: &Knot) -> (i32, Vec<i64>) {
    const L: usize = 128; // exponents of A: 2*idx - 128
    let pd = k.pd();
    let ord = order(&pd);
    // state: sorted list of open ends given by position lists; matching stored as bytes
    type P = [i32; L];
    let mut ends: Vec<usize> = vec![];
    let mut states: Vec<(u128, P)> = vec![(0, { let mut p = [0; L]; p[L / 2] = 1; p })];
    for &c in &ord {
        let x = pd[c];
        // new list of ends
        let all: Vec<usize> = { let mut v = ends.clone(); for &a in &x { v.push(a) } v }; // positions; ends may be doubled
        let e = ends.len();
        let mut glue = vec![usize::MAX; e + 4];
        for i in 0..e + 4 { for j in 0..i { if all[i] == all[j] { glue[i] = j; glue[j] = i } } }
        let newpos: Vec<usize> = (0..e + 4).filter(|&i| glue[i] == usize::MAX).collect();
        let mut inv = vec![0usize; e + 4];
        for (q, &i) in newpos.iter().enumerate() { inv[i] = q }
        let mut out: Vec<(u128, P)> = Vec::with_capacity(states.len() * 2);
        for (key, p) in &states {
            for s in 0..2 {
                let mut mt = [0usize; 40];
                for i in 0..e { mt[i] = (key >> (5 * i) & 31) as usize }
                let pairs = if s == 0 { [(0, 1), (2, 3)] } else { [(0, 3), (1, 2)] };
                for (a, b) in pairs { mt[e + a] = e + b; mt[e + b] = e + a }
                let mut nk = 0u128; let mut vis = [false; 40]; let mut loops = 0;
                for &i in &newpos {
                    let mut j = mt[i]; vis[i] = true; vis[j] = true;
                    while glue[j] != usize::MAX { j = glue[j]; vis[j] = true; j = mt[j]; vis[j] = true; }
                    nk |= (inv[j] as u128) << (5 * inv[i]);
                }
                for i in 0..e + 4 { if !vis[i] { loops += 1; let mut j = i;
                    while !vis[j] { vis[j] = true; j = mt[j]; vis[j] = true; j = glue[j]; } } }
                // multiply by A^(+-1) * delta^loops; exponents all odd or even at a step: index by half steps
                let mut q = *p;
                // the factor A^(+1) is written as A * (1 or A^-2): common factor A per crossing taken out
                if s == 1 { for i in 0..L - 1 { q[i] = q[i + 1] } q[L - 1] = 0 }
                for _ in 0..loops { let mut r = [0i32; L]; for i in 1..L - 1 { r[i] = -q[i - 1] - q[i + 1] } q = r }
                if let Some(z) = out.iter_mut().find(|z| z.0 == nk) { for i in 0..L { z.1[i] += q[i] } } else { out.push((nk, q)) }
            }
        }
        ends = newpos.iter().map(|&i| all[i]).collect();
        states = out;
    }
    // the total has one factor delta too many
    finish(&states[0].1.iter().map(|&v| v as i128).collect::<Vec<_>>(), L as i64, k)
}

fn finish(p: &[i128], l: i64, k: &Knot) -> (i32, Vec<i64>) {
    // p[i] is the coefficient of A^(2i - l + n) of delta*<D>; divide by delta = -A^2 - A^-2
    let n = k.n as i64; let len = p.len();
    let mut r = p.to_vec(); let mut q = vec![0i128; len];
    // (-A^2 - A^-2) * q = p : lowest term of p at i comes from -q[i+1]
    for i in 0..len - 2 { if r[i] != 0 { let v = -r[i]; q[i + 1] = v; r[i] += v; r[i + 2] += v; } }
    assert!(r.iter().all(|&x| x == 0));
    let w = k.writhe() as i64; let sg: i128 = if w % 2 != 0 { -1 } else { 1 };
    let mut v: Vec<(i64, i128)> = vec![];
    for i in 0..len { if q[i] != 0 { let e = 2 * i as i64 - l + n - 3 * w; assert!(e.rem_euclid(4) == 0); v.push((-e / 4, sg * q[i])) } }
    let lo = v.iter().map(|x| x.0).min().unwrap(); let hi = v.iter().map(|x| x.0).max().unwrap();
    let mut c = vec![0i64; (hi - lo + 1) as usize];
    for (e, x) in v { c[(e - lo) as usize] = i64::try_from(x).unwrap() }
    (lo as i32, c)
}

pub fn gcd(a: i64, b: i64) -> i64 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t } a }
/// gcd of the coefficients of V - 1 (0 if V = 1)
pub fn g_of(v: &(i32, Vec<i64>)) -> i64 {
    let mut g = 0; let mut has0 = false;
    for (i, &c) in v.1.iter().enumerate() { let e = v.0 + i as i32; let c = if e == 0 { has0 = true; c - 1 } else { c }; g = gcd(g, c) }
    if !has0 { g = 1 } g
}
pub fn show(v: &(i32, Vec<i64>)) -> String { format!("{}|{}", v.0, v.1.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")) }

