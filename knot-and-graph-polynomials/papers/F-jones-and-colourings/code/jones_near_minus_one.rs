// The Jones polynomial near t = -1 modulo 3^39, for many links (Theorems 1.1 and 1.3, Section 7).
//
// Build: rustc -O -o jones_near_minus_one jones_near_minus_one.rs
// Run:   ./jones_near_minus_one THREADS < words.txt > out.txt
//
// Method (different from temperley_lieb.py, which uses the algebra of planar matchings):
// the Kauffman bracket as a state model on the tensor power of a 2-dimensional space.
// cup = |01> - A^-2 |10>, cap(01) = -A^2, cap(10) = 1, U = cup after cap, sigma = A + A^-1 U.
// Coefficients are kept in Z[A, 1/A] modulo (A^4 + 1)^M and modulo 3^39, written as
// A^r * p(y) with y = A^4 + 1 = (t + 1)/t and r in 0..3. So the output q_0, q_1, ... are the
// coefficients of V in powers of y, and y is x = t + 1 times a unit.
//
// Input lines:  name TYPE letters...
//   TYPE = n  or Bn : closure of a braid on n strands (first strand left open, result is <D>/delta)
//   TYPE = Pn       : plat closure of a braid on n strands, caps (1,2),(3,4),...
//   TYPE = Zn       : pretzel-type closure, caps (2,3),(4,5),...,(n,1) at top and bottom
//   TYPE = Cn       : braid on n strands, plat caps at the bottom and pretzel-type caps at the top
// Output per line: name type N len comps d nu r q=[...] v3=[...] level k
//   d  = dimension over Z/3 of H_1 of the double branched cover (from 3-colourings of the diagram)
//   nu = the same over the field with 2^61 - 1 elements (the first Betti number, with high probability)
use std::io::{self, BufRead, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const M: usize = 12;
const P: i64 = 4052555153018976267; // 3^39
const EMPTY: u8 = 255;

#[derive(Clone, Copy)]
struct Elem { r: u8, p: [i64; M] }

#[inline] fn addm(a: i64, b: i64) -> i64 { let s = a + b; if s >= P { s - P } else { s } }
#[inline] fn subm(a: i64, b: i64) -> i64 { let s = a - b; if s < 0 { s + P } else { s } }

fn zero() -> Elem { Elem { r: EMPTY, p: [0; M] } }
fn is_zero(e: &Elem) -> bool { e.r == EMPTY || e.p.iter().all(|&c| c == 0) }

fn neg(e: Elem) -> Elem { let mut q = e; for j in 0..M { q.p[j] = subm(0, e.p[j]); } q }

// multiply by A^k
fn mul_pow(e: Elem, k: i32) -> Elem {
    if e.r == EMPTY { return e; }
    let mut ex = e.r as i32 + k;
    let mut p = e.p;
    while ex >= 4 { // times A^4 = y - 1
        let mut q = [0i64; M];
        for j in 0..M { let prev = if j > 0 { p[j - 1] } else { 0 }; q[j] = subm(prev, p[j]); }
        p = q; ex -= 4;
    }
    while ex < 0 { // times A^-4 = -(1 + y + y^2 + ...)
        let mut q = [0i64; M]; let mut acc = 0i64;
        for j in 0..M { acc = addm(acc, p[j]); q[j] = subm(0, acc); }
        p = q; ex += 4;
    }
    Elem { r: ex as u8, p }
}
// times (2 + y + y^2 + ...) = 1 - A^-4
fn mul_two_plus(e: Elem) -> Elem {
    if e.r == EMPTY { return e; }
    let mut q = [0i64; M]; let mut acc = 0i64;
    for j in 0..M { acc = addm(acc, e.p[j]); q[j] = addm(acc, e.p[j]); }
    Elem { r: e.r, p: q }
}
// times (2 - y) = 1 - A^4
fn mul_two_minus(e: Elem) -> Elem {
    if e.r == EMPTY { return e; }
    let mut q = [0i64; M];
    for j in 0..M { let prev = if j > 0 { e.p[j - 1] } else { 0 }; q[j] = subm(addm(e.p[j], e.p[j]), prev); }
    Elem { r: e.r, p: q }
}
fn add(a: Elem, b: Elem) -> Elem {
    if is_zero(&a) { return b; }
    if is_zero(&b) { return a; }
    assert!(a.r == b.r, "classes of exponents differ: {} {}", a.r, b.r);
    let mut q = a; for j in 0..M { q.p[j] = addm(a.p[j], b.p[j]); } q
}

fn mulmod(a: u64, b: u64, p: u64) -> u64 { ((a as u128 * b as u128) % p as u128) as u64 }
fn powmod(mut a: u64, mut e: u64, p: u64) -> u64 { let mut r = 1u64; while e > 0 { if e & 1 == 1 { r = mulmod(r, a, p); } a = mulmod(a, a, p); e >>= 1; } r }

// dimension of the space of colourings over the field with p elements, minus 1
fn colour_dim(n: usize, word: &[i32], bottom: &[(usize, usize)], top: &[(usize, usize)], open: bool, p: u64) -> i64 {
    let kpar = bottom.len() + if open { 1 } else { 0 };
    let mut rows = vec![vec![0u64; kpar]; n];
    for (idx, &(a, b)) in bottom.iter().enumerate() { rows[a][idx] = 1; rows[b][idx] = 1; }
    if open { rows[0][kpar - 1] = 1; }
    for &g in word {
        let i = (g.abs() - 1) as usize;
        let (a, b) = (rows[i].clone(), rows[i + 1].clone());
        if g > 0 { // (a, b) -> (2a - b, a)
            for c in 0..kpar { rows[i][c] = (2 * a[c] % p + p - b[c]) % p; }
            rows[i + 1] = a;
        } else { // (a, b) -> (b, 2b - a)
            for c in 0..kpar { rows[i + 1][c] = (2 * b[c] % p + p - a[c]) % p; }
            rows[i] = b;
        }
    }
    let mut cons: Vec<Vec<u64>> = Vec::new();
    for &(a, b) in top { cons.push((0..kpar).map(|c| (rows[a][c] + p - rows[b][c]) % p).collect()); }
    if open { let mut v = rows[0].clone(); v[kpar - 1] = (v[kpar - 1] + p - 1) % p; cons.push(v); }
    // rank by elimination
    let mut rank = 0usize;
    for c in 0..kpar {
        let mut piv = None;
        for r in rank..cons.len() { if cons[r][c] != 0 { piv = Some(r); break; } }
        if let Some(pr) = piv {
            cons.swap(rank, pr);
            let inv = powmod(cons[rank][c], p - 2, p);
            for r in 0..cons.len() {
                if r != rank && cons[r][c] != 0 {
                    let f = mulmod(cons[r][c], inv, p);
                    for cc in 0..kpar { let t = mulmod(f, cons[rank][cc], p); cons[r][cc] = (cons[r][cc] + p - t) % p; }
                }
            }
            rank += 1;
        }
    }
    kpar as i64 - rank as i64 - 1
}

fn components(n: usize, word: &[i32], bottom: &[(usize, usize)], top: &[(usize, usize)], open: bool) -> usize {
    let mut lab: Vec<usize> = (0..n).collect();
    for &g in word { let i = (g.abs() - 1) as usize; lab.swap(i, i + 1); }
    let mut par: Vec<usize> = (0..n).collect();
    fn find(par: &mut Vec<usize>, mut a: usize) -> usize { while par[a] != a { par[a] = par[par[a]]; a = par[a]; } a }
    for &(a, b) in bottom { let (x, y) = (find(&mut par, a), find(&mut par, b)); par[x] = y; }
    for &(a, b) in top { let (x, y) = (find(&mut par, lab[a]), find(&mut par, lab[b])); par[x] = y; }
    if open { let (x, y) = (find(&mut par, lab[0]), find(&mut par, 0)); par[x] = y; }
    let mut s = std::collections::HashSet::new();
    for a in 0..n { let f = find(&mut par, a); s.insert(f); }
    s.len()
}

fn v3(c: i64) -> i32 { if c == 0 { return -1; } let mut c = c; let mut v = 0; while c % 3 == 0 { c /= 3; v += 1; } v }

fn process(line: &str) -> String {
    let tok: Vec<&str> = line.split_whitespace().collect();
    if tok.len() < 2 { return String::new(); }
    let name = tok[0];
    let (ty, nstr) = { let t = tok[1]; let c = t.chars().next().unwrap(); if c.is_ascii_digit() { ('B', t.parse::<usize>().unwrap()) } else { (c, t[1..].parse::<usize>().unwrap()) } };
    let word: Vec<i32> = tok[2..].iter().map(|s| s.parse::<i32>().unwrap()).collect();
    // total number of positions and the matchings (0-based positions)
    let (n, bottom, top, open): (usize, Vec<(usize, usize)>, Vec<(usize, usize)>, bool) = match ty {
        'B' => { let n = 2 * nstr - 1; let m: Vec<(usize, usize)> = (1..nstr).map(|i| (i, 2 * nstr - 1 - i)).collect(); (n, m.clone(), m, true) }
        'P' => { let m: Vec<(usize, usize)> = (0..nstr / 2).map(|i| (2 * i, 2 * i + 1)).collect(); (nstr, m.clone(), m, false) }
        'Z' => { let mut m: Vec<(usize, usize)> = (0..nstr / 2 - 1).map(|i| (2 * i + 1, 2 * i + 2)).collect(); m.push((0, nstr - 1)); (nstr, m.clone(), m, false) }
        'C' => { let b: Vec<(usize, usize)> = (0..nstr / 2).map(|i| (2 * i, 2 * i + 1)).collect(); let mut m: Vec<(usize, usize)> = (0..nstr / 2 - 1).map(|i| (2 * i + 1, 2 * i + 2)).collect(); m.push((0, nstr - 1)); (nstr, b, m, false) }
        _ => panic!("unknown type"),
    };
    for &g in &word { assert!(g != 0 && (g.abs() as usize) < n, "letter out of range in {}", name); }
    let d = colour_dim(n, &word, &bottom, &top, open, 3);
    let nu = colour_dim(n, &word, &bottom, &top, open, 2305843009213693951);
    let comps = components(n, &word, &bottom, &top, open);
    // state vector on all masks of the right weight
    let weight = bottom.len();
    let mut masks: Vec<u32> = Vec::new();
    let mut idx = vec![u32::MAX; 1usize << n];
    for m in 0u32..(1u32 << n) { if m.count_ones() as usize == weight { idx[m as usize] = masks.len() as u32; masks.push(m); } }
    let mut v: Vec<Elem> = vec![zero(); masks.len()];
    let mut one = zero(); one.r = 0; one.p[0] = 1;
    for asg in 0u32..(1u32 << bottom.len()) {
        let mut m = 0u32; let mut e = one;
        for (k, &(a, b)) in bottom.iter().enumerate() {
            if (asg >> k) & 1 == 0 { m |= 1 << b; } else { m |= 1 << a; e = neg(mul_pow(e, -2)); }
        }
        v[idx[m as usize] as usize] = e;
    }
    for &g in &word {
        let bi = (g.abs() - 1) as u32; let bj = bi + 1;
        for t in 0..masks.len() {
            let m = masks[t];
            let l = (m >> bi) & 1; let rr = (m >> bj) & 1;
            if l == rr { v[t] = mul_pow(v[t], if g > 0 { 1 } else { -1 }); }
            else if l == 0 { // m is "01": left position 0, right position 1
                let t10 = idx[(m ^ (1 << bi) ^ (1 << bj)) as usize] as usize;
                let (v01, v10) = (v[t], v[t10]);
                if g > 0 {
                    v[t10] = add(mul_pow(v01, -1), mul_pow(mul_two_plus(v10), 1));
                    v[t] = mul_pow(v10, -1);
                } else {
                    v[t] = add(mul_pow(mul_two_minus(v01), -1), mul_pow(v10, 1));
                    v[t10] = mul_pow(v01, 1);
                }
            }
        }
    }
    let mut res = zero();
    for asg in 0u32..(1u32 << top.len()) {
        let mut m = 0u32; let mut neg_count = 0; let mut pw = 0;
        for (k, &(a, b)) in top.iter().enumerate() {
            if (asg >> k) & 1 == 0 { m |= 1 << b; neg_count += 1; pw += 2; } else { m |= 1 << a; }
        }
        // for the open strand the mask has position 0 equal to 0 automatically
        let mut e = mul_pow(v[idx[m as usize] as usize], pw);
        if neg_count % 2 == 1 { e = neg(e); }
        res = add(res, e);
    }
    let mut shift = 0usize;
    if open {
        let w: i32 = word.iter().map(|&g| if g > 0 { 1 } else { -1 }).sum();
        res = mul_pow(res, -3 * w); if w.rem_euclid(2) == 1 { res = neg(res); }
    } else {
        // divide by delta = -A^-2 * y
        assert!(res.r == EMPTY || res.p[0] == 0, "bracket not divisible by delta in {}", name);
        if res.r != EMPTY { for j in 0..M - 1 { res.p[j] = res.p[j + 1]; } res.p[M - 1] = 0; res = neg(mul_pow(res, 2)); }
        shift = 1;
    }
    let q: Vec<i64> = (0..M - shift).map(|j| { let c = res.p[j]; if c > P / 2 { c - P } else { c } }).collect();
    let vs: Vec<i32> = q.iter().map(|&c| v3(c)).collect();
    let mut level = 1000; let mut k = -1i32;
    for (j, &x) in vs.iter().enumerate() { if x >= 0 { level = level.min(j as i32 + 2 * x); if x == 0 && k < 0 { k = j as i32; } } }
    let rcl = if res.r == EMPTY { -1 } else { res.r as i32 };
    format!("{} type={}{} len={} comps={} d={} nu={} r={} q={:?} v3={:?} level={} k={}\n", name, ty, nstr, word.len(), comps, d, nu, rcl, q, vs, level, k)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let threads: usize = if args.len() > 1 { args[1].parse().unwrap() } else { 1 };
    let stdin = io::stdin();
    let lines: Vec<String> = stdin.lock().lines().map(|l| l.unwrap()).filter(|l| !l.trim().is_empty() && !l.starts_with('#')).collect();
    let lines = Arc::new(lines);
    let next = Arc::new(AtomicUsize::new(0));
    let out = Arc::new(Mutex::new(vec![String::new(); lines.len()]));
    let mut hs = Vec::new();
    for _ in 0..threads {
        let (lines, next, out) = (lines.clone(), next.clone(), out.clone());
        hs.push(std::thread::spawn(move || loop {
            let i = next.fetch_add(1, Ordering::SeqCst);
            if i >= lines.len() { break; }
            let s = process(&lines[i]);
            out.lock().unwrap()[i] = s;
        }));
    }
    for h in hs { h.join().unwrap(); }
    let o = out.lock().unwrap();
    let so = io::stdout(); let mut w = io::BufWriter::new(so.lock());
    for s in o.iter() { w.write_all(s.as_bytes()).unwrap(); }
}
