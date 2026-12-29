// First program for Remark 5.8 of the paper. Tests Theorem 1.1, Corollary 1.2, Theorem 1.3 of the paper
// (called Q below) and statement P (no link with d = 4 has rho = 1, Proposition 5.5) on integer Jones polynomials of knots, read from standard input.
//
// Two line formats are read:
//   CODE,x^28-x^26+2-x^-2      the Dartmouth table (x^2 = t)
//   NAME,1,-2|1 -1 2 -2        our own program (lowest power of t | coefficients)
// Everything is exact integer arithmetic. With z = e^(i pi/3) and V(z) = a + b z, |V(z)|^2 = a^2 + ab + b^2,
// and this must be 3^d (Lickorish and Millett). Every line must also satisfy V(1) = 1 and V = 1 at the cube
// root of unity; lines that fail are counted and printed.
// The coefficients c_j are computed twice: for V = t^m * sum c_j x^j with m the lowest power, and for the
// expansion of V itself around t = -1 (powers of t expanded too). The outcomes must agree.
// With CENSUS_LINKS=1 in the environment the two classical checks (valid for knots only) are left out; for links the
// lowest power given may be any integer, because a factor t^(1/2) changes none of the tests.
// Build: rustc -O -o census census.rs
// Usage: ./census THREADS LABEL OUTFILE < table ; lines with d >= 3 are written to OUTFILE, counts to stdout.
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::sync::{mpsc, Arc, Mutex};

type P = (i64, Vec<i64>); // lowest power of t, coefficients

fn parse_poly(b: &[u8]) -> Option<P> {
    if let Some(p) = b.iter().position(|&c| c == b'|') {
        let m: i64 = std::str::from_utf8(&b[..p]).ok()?.trim().parse().ok()?;
        let mut v = Vec::with_capacity(24);
        for t in std::str::from_utf8(&b[p + 1..]).ok()?.split_ascii_whitespace() { v.push(t.parse().ok()?); }
        return trim(m, v);
    }
    let mut terms: Vec<(i64, i64)> = Vec::with_capacity(24);
    let (mut i, n) = (0, b.len());
    while i < n {
        let mut s = 1;
        if b[i] == b'+' { i += 1 } else if b[i] == b'-' { s = -1; i += 1 } else if i > 0 { return None }
        let (mut c, mut dig) = (0i64, false);
        while i < n && b[i].is_ascii_digit() { c = c * 10 + (b[i] - b'0') as i64; i += 1; dig = true }
        if !dig { c = 1 }
        if i < n && b[i] == b'*' { i += 1 }
        let mut e = 0i64;
        if i < n && b[i] == b'x' {
            i += 1; e = 1;
            if i < n && b[i] == b'^' {
                i += 1;
                let mut es = 1;
                if i < n && b[i] == b'-' { es = -1; i += 1 }
                let st = i; e = 0;
                while i < n && b[i].is_ascii_digit() { e = e * 10 + (b[i] - b'0') as i64; i += 1 }
                if st == i { return None }
                e *= es;
            }
        } else if !dig { return None }
        if e & 1 != 0 { return None }
        terms.push((e / 2, s * c));
    }
    let lo = terms.iter().map(|t| t.0).min()?;
    let hi = terms.iter().map(|t| t.0).max()?;
    let mut v = vec![0; (hi - lo + 1) as usize];
    for (e, c) in terms { v[(e - lo) as usize] += c }
    trim(lo, v)
}
fn trim(mut m: i64, mut v: Vec<i64>) -> Option<P> {
    while v.last() == Some(&0) { v.pop(); }
    let z = v.iter().take_while(|&&c| c == 0).count();
    v.drain(..z); m += z as i64;
    if v.is_empty() { None } else { Some((m, v)) }
}
// c_0..c_6 of sum a_i t^(m+i) in powers of x = t + 1; binomial coefficients of negative numbers allowed.
fn taylor(m: i64, a: &[i64]) -> [i128; 7] {
    let mut c = [0i128; 7];
    for (i, &ai) in a.iter().enumerate() {
        let e = m + i as i64;
        let mut bin: i128 = 1;
        for j in 0..7 {
            if j > 0 { bin = bin * (e as i128 - j as i128 + 1) / j as i128 }
            let s = if (e - j as i64) & 1 == 0 { 1 } else { -1 };
            c[j] += s * bin * ai as i128;
        }
    }
    c
}
// The largest n <= 7 with V in J_n, seen from c_0..c_6 (J_n is a monomial ideal, so test each coefficient).
fn level(c: &[i128; 7]) -> u32 { (0..7).map(|j| if c[j] == 0 { 7 } else { (2 * v3(c[j]) + j as u32).min(7) }).min().unwrap() }
fn v3(mut x: i128) -> u32 { if x == 0 { return 99 } let mut k = 0; while x % 3 == 0 { x /= 3; k += 1 } k }
// rho for d = 4 (Section 5 of the paper): u = c_2/3, w = c_4 modulo 3, rho = u/(w-u). 9 = "not defined".
fn rho(c: &[i128; 7]) -> i32 {
    if level(c) < 4 { return 9 }
    let u = (c[2] / 3).rem_euclid(3); let w = c[4].rem_euclid(3);
    match (w - u).rem_euclid(3) { 0 => 9, 1 => [0, 1, -1][u as usize], _ => [0, -1, 1][u as usize] }
}
#[derive(Default)]
struct Tally { n: BTreeMap<String, u64>, bad: Vec<String>, out: Vec<u8> }
fn work(line: &[u8], t: &mut Tally, links: bool) {
    let c = |t: &mut Tally, k: String| *t.n.entry(k).or_insert(0) += 1;
    if line.is_empty() { return }
    let parts = match line.iter().position(|&x| x == b',') { Some(p) => p, None => { t.bad.push("no comma".into()); return } };
    let name = &line[..parts];
    let rest = &line[parts + 1..];
    let body = if rest.contains(&b'|') { &rest[rest.iter().position(|&x| x == b',').map_or(0, |p| p + 1)..] } else { rest };
    let fail = |t: &mut Tally, w: &str| if t.bad.len() < 50 { t.bad.push(format!("{} {}", w, String::from_utf8_lossy(line))) };
    let (m, a) = match parse_poly(body) { Some(p) => p, None => { c(t, "unreadable".into()); fail(t, "unreadable"); return } };
    c(t, "knots".into());
    let (mut sum, mut r3, mut va, mut vb) = (0i64, [0i64; 3], 0i64, 0i64);
    for (i, &x) in a.iter().enumerate() {
        let e = m + i as i64;
        sum += x; r3[e.rem_euclid(3) as usize] += x;
        match e.rem_euclid(6) { 0 => va += x, 1 => vb += x, 2 => { va -= x; vb += x } 3 => va -= x, 4 => vb -= x, _ => { va += x; vb -= x } }
    }
    // V = 1 at the cube root of unity means r0 - r2 = 1 and r1 - r2 = 0
    if !links && (sum != 1 || r3[0] - r3[2] != 1 || r3[1] != r3[2]) { c(t, "fails V(1)=1 or V(cube root)=1".into()); fail(t, "classical"); return }
    let mut q = va * va + va * vb + vb * vb;
    let mut d = 0u32;
    while q > 1 && q % 3 == 0 { q /= 3; d += 1 }
    if q != 1 { c(t, "|V(z)|^2 not a power of 3".into()); fail(t, "norm"); return }
    c(t, format!("d={}", d));
    let c1 = taylor(0, &a);
    if d >= 1 {
        let w = v3(c1[1]);
        if w < d - 1 { c(t, format!("VIOLATION c_1, d={}", d)); fail(t, "VIOLATION-c1") }
        if w == d - 1 { c(t, format!("d={} v3(c_1)=d-1 exactly", d)) }
    }
    if d < 3 { return }
    let c2 = taylor(m, &a);
    let (l1, l2) = (level(&c1), level(&c2));
    if l1 != l2 || (d == 4 && rho(&c1) != rho(&c2)) || (v3(c1[1]) >= d - 1) != (v3(c2[1]) >= d - 1) { c(t, "the two expansions disagree".into()); fail(t, "expansions") }
    let k = c1.iter().position(|x| x % 3 != 0).map_or(7, |x| x);
    c(t, format!("d={} level(<=7)={}", d, l1));
    c(t, format!("d={} k(<=7)={}", d, k));
    let mut r = 9;
    if d >= 4 && l1 < 4 { c(t, format!("VIOLATION J_4, d={}", d)); fail(t, "VIOLATION-J4") }
    if d == 4 {
        r = rho(&c1);
        c(t, format!("d=4 rho={}", r));
        if r == 1 { fail(t, "COUNTEREXAMPLE-P") }
        if r == 9 { fail(t, "RHO-UNDEFINED") }
    }
    if d >= 5 {
        let ok = c1[2] % 9 == 0 && c1[4] % 3 == 0;
        if ok != (l1 >= 5) { c(t, "Q: coefficient test and level disagree".into()); fail(t, "Q-forms") }
        c(t, format!("d>=5 Q {}", if l1 >= 5 { "holds" } else { "FAILS" }));
        if l1 < 5 { fail(t, "COUNTEREXAMPLE-Q") }
    }
    // Output: d rho level k | lowest power|coefficients | the same for the smaller of V and its mirror image | name
    let s: Vec<String> = a.iter().map(|x| x.to_string()).collect();
    let hi = m + a.len() as i64 - 1;
    let mut rv = a.clone(); rv.reverse();
    let (cm, ca) = if (-hi, &rv) < (m, &a) { (-hi, rv) } else { (m, a.clone()) };
    let cs: Vec<String> = ca.iter().map(|x| x.to_string()).collect();
    writeln!(t.out, "{}\t{}\t{}\t{}\t{}|{}\t{}|{}\t{}", d, r, l1, k, m, s.join(" "), cm, cs.join(" "), String::from_utf8_lossy(name)).unwrap();
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let nt: usize = a[1].parse().unwrap();
    let (tx, rx) = mpsc::sync_channel::<Vec<u8>>(2 * nt);
    let rx = Arc::new(Mutex::new(rx));
    let hs: Vec<_> = (0..nt).map(|_| { let rx = rx.clone(); std::thread::spawn(move || {
        let mut t = Tally::default(); let links = std::env::var_os("CENSUS_LINKS").is_some();
        loop { let b = match rx.lock().unwrap().recv() { Ok(b) => b, Err(_) => break };
            for l in b.split(|&c| c == b'\n') { let l = if l.last() == Some(&b'\r') { &l[..l.len() - 1] } else { l }; work(l, &mut t, links) } }
        t }) }).collect();
    let mut inp = std::io::stdin().lock();
    let mut carry: Vec<u8> = Vec::new();
    loop {
        let mut b = std::mem::take(&mut carry); let st = b.len();
        b.resize(st + (4 << 20), 0);
        let mut f = st;
        while f < b.len() { let r = inp.read(&mut b[f..]).unwrap(); if r == 0 { break } f += r }
        let eof = f < b.len(); b.truncate(f);
        if !eof { let p = b.iter().rposition(|&c| c == b'\n').unwrap() + 1; carry = b.split_off(p) }
        tx.send(b).unwrap();
        if eof { break }
    }
    drop(tx);
    let mut n: BTreeMap<String, u64> = BTreeMap::new();
    let mut out = std::io::BufWriter::new(std::fs::File::create(&a[3]).unwrap());
    let mut bad = vec![];
    for h in hs { let t = h.join().unwrap(); for (k, v) in t.n { *n.entry(k).or_insert(0) += v } out.write_all(&t.out).unwrap(); bad.extend(t.bad) }
    for (k, v) in &n { println!("{}\t{}\t{}", a[2], k, v) }
    for b in bad { println!("{}\tLINE\t{}", a[2], b) }
}
