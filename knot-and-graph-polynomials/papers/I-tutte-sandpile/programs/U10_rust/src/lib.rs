//! Referee's own tools: N[c,m], p-parts of the invariant factors, the tests.
use std::collections::{HashMap, HashSet, VecDeque};

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    pub fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    pub fn unit(&mut self) -> f64 { self.next() as f64 / (1u64 << 53) as f64 }
}

#[derive(Clone, Debug)]
pub struct Graph { pub n: usize, pub e: Vec<(usize, usize)> }

pub fn components(g: &Graph) -> usize {
    let mut p: Vec<usize> = (0..g.n).collect();
    fn f(p: &mut Vec<usize>, x: usize) -> usize { let mut x = x; while p[x] != x { p[x] = p[p[x]]; x = p[x]; } x }
    let mut k = g.n;
    for &(a, b) in &g.e { let (x, y) = (f(&mut p, a), f(&mut p, b)); if x != y { p[x] = y; k -= 1; } }
    k
}

/// N[c][m] for c+m <= deg, exact, by a sweep over the edges with set partitions of the active vertices.
pub fn ntable(g: &Graph, deg: usize) -> Vec<Vec<i128>> {
    let w = deg + 1;
    let comps = components(g);
    // order the vertices greedily: next the vertex with most edges to those already placed
    let mut placed = vec![false; g.n]; let mut order = vec![];
    for _ in 0..g.n {
        let mut best = (-1i64, 0);
        for v in 0..g.n { if !placed[v] {
            let mut s = 0i64; let mut open = 0i64;
            for &(a, b) in &g.e { if a != b { if a == v { if placed[b] { s += 1 } else { open += 1 } } if b == v { if placed[a] { s += 1 } else { open += 1 } } } }
            let q = 1000 * s - open + 100;
            let q = q.max(0);
            if q > best.0 { best = (q, v) } } }
        placed[best.1] = true; order.push(best.1);
    }
    let mut pos = vec![0; g.n]; for (i, &v) in order.iter().enumerate() { pos[v] = i }
    let mut es: Vec<(usize, usize)> = g.e.iter().map(|&(a, b)| (pos[a].max(pos[b]), pos[a].min(pos[b]))).collect();
    es.sort();
    let mut last = vec![0usize; g.n]; // last edge index touching the vertex
    for (i, &(a, b)) in es.iter().enumerate() { last[a] = last[a].max(i + 1); last[b] = last[b].max(i + 1) }
    // state: label for each vertex position, 255 = not active. finished components counted in u-degree.
    type P = Vec<i128>;
    // c is counted as (components - comps): we allow total up to deg + comps
    let cw = w + comps;
    let mut st: HashMap<Vec<u8>, P> = HashMap::new();
    let mut one = vec![0i128; cw * w]; one[0] = 1;
    st.insert(vec![], one);
    let mut active: Vec<usize> = vec![];
    let mut placed_n = 0;
    let canon = |s: &Vec<u8>| -> Vec<u8> { let mut m = [255u8; 256]; let mut c = 0; s.iter().map(|&x| { if m[x as usize] == 255 { m[x as usize] = c; c += 1 } m[x as usize] }).collect() };
    let add = |st: &mut HashMap<Vec<u8>, P>, k: Vec<u8>, p: &P, dc: usize, dm: usize| {
        let t = st.entry(k).or_insert_with(|| vec![0; cw * w]);
        for c in 0..cw - dc { for m in 0..w - dm { let x = p[c * w + m]; if x != 0 { t[(c + dc) * w + m + dm] += x } } }
    };
    let mut done = 0usize;
    let retire = |st: &mut HashMap<Vec<u8>, P>, active: &mut Vec<usize>, i: usize| {
        let old = std::mem::take(st);
        for (k, p) in old {
            let lab = k[i]; let mut nk = k.clone(); nk.remove(i);
            let dc = if nk.contains(&lab) { 0 } else { 1 };
            add(st, canon(&nk), &p, dc, 0);
        }
        active.remove(i);
    };
    for i in 0..=es.len() {
        let upto = if i < es.len() { es[i].0 + 1 } else { g.n };
        while placed_n < upto {
            let v = placed_n; placed_n += 1;
            active.push(v);
            let old = std::mem::take(&mut st);
            for (mut k, p) in old { let m = k.iter().max().map_or(0, |x| x + 1); k.push(m); st.insert(k, p); }
            if last[v] <= i && !(i < es.len() && last[v] > i) { let j = active.len() - 1; retire(&mut st, &mut active, j); }
        }
        if i == es.len() { break }
        let (a, b) = es[i];
        let ia = active.iter().position(|&x| x == a).unwrap(); let ib = active.iter().position(|&x| x == b).unwrap();
        let old = std::mem::take(&mut st);
        for (k, p) in old {
            add(&mut st, k.clone(), &p, 0, 0);
            if k[ia] == k[ib] { add(&mut st, k, &p, 0, 1) }
            else { let (x, y) = (k[ia], k[ib]); let nk: Vec<u8> = k.iter().map(|&z| if z == y { x } else { z }).collect(); add(&mut st, canon(&nk), &p, 0, 0) }
        }
        done += 1;
        for v in [a, b] { if last[v] == done { if let Some(j) = active.iter().position(|&x| x == v) { retire(&mut st, &mut active, j) } } }
    }
    assert!(active.is_empty() && st.len() == 1);
    let p = &st[&vec![]];
    let mut r = vec![vec![0i128; w]; w];
    for c in 0..w { for m in 0..w - c { r[c][m] = p[(c + comps) * w + m] } }
    r
}

pub fn nbrute(g: &Graph, deg: usize) -> Vec<Vec<i128>> {
    let comps = components(g); let mut r = vec![vec![0i128; deg + 1]; deg + 1];
    for s in 0..1u64 << g.e.len() {
        let h = Graph { n: g.n, e: (0..g.e.len()).filter(|i| s >> i & 1 == 1).map(|i| g.e[i]).collect() };
        let k = components(&h); let c = k - comps; let m = h.e.len() + k - g.n;
        if c + m <= deg { r[c][m] += 1 }
    }
    r
}

/// Valuations at p of the invariant factors of K, in increasing order (zeros included).
pub fn vals(g: &Graph, p: u64) -> Vec<u32> {
    let mut q: i128 = 1; let mut cap = 0u32; while q * (p as i128) < (1i128 << 60) { q *= p as i128; cap += 1 }
    let n = g.n; let mut a = vec![vec![0i128; n]; n];
    for &(x, y) in &g.e { if x != y { a[x][x] += 1; a[y][y] += 1; a[x][y] -= 1; a[y][x] -= 1 } }
    for r in a.iter_mut() { for x in r.iter_mut() { *x = x.rem_euclid(q) } }
    let val = |x: i128| -> u32 { if x == 0 { return cap } let mut x = x; let mut v = 0; while x % p as i128 == 0 { x /= p as i128; v += 1 } v };
    let mut out = vec![];
    for s in 0..n {
        let mut best = (cap + 1, 0, 0);
        for i in s..n { for j in s..n { let v = val(a[i][j]); if v < best.0 { best = (v, i, j) } } }
        let (v, i, j) = best; out.push(v);
        if v >= cap { for _ in s + 1..n { out.push(cap) } break }
        a.swap(s, i); for r in a.iter_mut() { r.swap(s, j) }
        let pv = (p as i128).pow(v); let unit = a[s][s] / pv;
        // inverse of the unit modulo q by Newton steps from the inverse modulo p
        let mut inv = (1..p as i128).find(|t| t * (unit % p as i128) % p as i128 == 1).unwrap();
        for _ in 0..7 { let e = (2 - (unit * inv) % q).rem_euclid(q); inv = inv * e % q }
        for i in s + 1..n { let f = (a[i][s] / pv) * inv % q; if f != 0 { for j in s..n { let t = f * a[s][j] % q; a[i][j] = (a[i][j] - t).rem_euclid(q) } } }
    }
    let k = components(g); out.truncate(n - k); out
}

pub fn binom(n: usize, k: usize) -> i128 { if k > n { return 0 } let mut r = 1i128; for i in 0..k { r = r * (n - i) as i128 / (i + 1) as i128 } r }
pub fn vp(x: i128, p: i128) -> u32 { if x == 0 { return 999 } let mut x = x; let mut v = 0; while x % p == 0 { x /= p; v += 1 } v }
pub fn fitt(v: &[u32], k: usize) -> u32 { if k >= v.len() { 0 } else { v[..v.len() - k].iter().sum() } }
/// S_{k,i} = sum_m C(m,i) N[k-m,m]
pub fn ski(t: &[Vec<i128>], k: usize, i: usize) -> i128 { (0..=k).map(|m| binom(m, i) * t[k - m][m]).sum() }

/// First (k,i) at which Theorem B fails, if any. Needs the table up to degree b.
pub fn thm_b(t: &[Vec<i128>], b: usize) -> Option<(usize, usize)> {
    for k in 0..t.len() { for i in 0..=k { if k + i < b && vp(ski(t, k, i), 2) < (b - k - i) as u32 { return Some((k, i)) } } } None
}
pub fn conj(t: &[Vec<i128>], v: &[u32]) -> Option<(usize, usize)> {
    let b = v.iter().filter(|x| **x > 0).count();
    for k in 0..t.len() { if 2 * k <= b { for i in 0..=k { if vp(ski(t, k, i), 2) < (k - i) as u32 + fitt(v, 2 * k) { return Some((k, i)) } } } } None
}
/// coefficients of the Tutte polynomial along u=-x, v=x/(1-x)
pub fn cj(t: &[Vec<i128>], j: usize) -> i128 {
    let mut s = 0; for c in 0..=j { for m in 0..=j - c { let r = j - c; // coefficient of x^r in (x/(1-x))^m
        let a = if m == 0 { (r == 0) as i128 } else { binom(r - 1, m - 1) * (r >= m) as i128 };
        if r == 0 && m > 0 { continue }
        s += if c % 2 == 1 { -a } else { a } * t[c][m] } } s
}

// ---------- Delta-Y reducibility ----------
type Adj = Vec<u32>;
/// (D1)-(D4) and removal of isolated vertices until nothing changes. Result is simple with minimum degree >= 3.
pub fn simplify(g: &Graph) -> Adj {
    let mut a: Vec<u32> = vec![0; g.n];
    for &(x, y) in &g.e { if x != y { a[x] |= 1 << y; a[y] |= 1 << x } }
    simplify_adj(a)
}
pub fn simplify_adj(mut a: Adj) -> Adj {
    loop {
        let mut ch = false;
        for v in 0..a.len() {
            let d = a[v].count_ones();
            if d == 1 { let x = a[v].trailing_zeros() as usize; a[v] = 0; a[x] &= !(1 << v); ch = true }
            else if d == 2 { let x = a[v].trailing_zeros() as usize; let y = 31 - a[v].leading_zeros() as usize; a[v] = 0; a[x] &= !(1 << v); a[y] &= !(1 << v); a[x] |= 1 << y; a[y] |= 1 << x; ch = true }
        }
        // bridges between larger parts are contracted
        if !ch { 'o: for v in 0..a.len() { for w in v + 1..a.len() { if a[v] >> w & 1 == 1 {
            let mut seen = 1u32 << v; loop { let mut nx = seen; for x in 0..a.len() { if seen >> x & 1 == 1 { let mut z = a[x]; if x == v { z &= !(1 << w) } nx |= z } } if nx == seen { break } seen = nx }
            if seen >> w & 1 == 0 { let z = a[w] & !(1 << v); a[w] = 0; a[v] &= !(1 << w); for x in 0..a.len() { if z >> x & 1 == 1 { a[x] &= !(1 << w); a[x] |= 1 << v; a[v] |= 1 << x } } ch = true; break 'o }
        } } } }
        if !ch { break }
    }
    let keep: Vec<usize> = (0..a.len()).filter(|&v| a[v] != 0).collect();
    keep.iter().map(|&v| { let mut r = 0; for (i, &w) in keep.iter().enumerate() { if a[v] >> w & 1 == 1 { r |= 1 << i } } r }).collect()
}
pub fn ecount(a: &Adj) -> u32 { a.iter().map(|x| x.count_ones()).sum::<u32>() / 2 }
fn refine(a: &Adj, col: &mut Vec<u32>) {
    let n = a.len();
    loop {
        let sig: Vec<(u32, Vec<u32>)> = (0..n).map(|v| { let mut s: Vec<u32> = (0..n).filter(|&w| a[v] >> w & 1 == 1).map(|w| col[w]).collect(); s.sort(); (col[v], s) }).collect();
        let mut u: Vec<&(u32, Vec<u32>)> = sig.iter().collect(); u.sort(); u.dedup();
        let nc: Vec<u32> = sig.iter().map(|s| u.binary_search(&s).unwrap() as u32).collect();
        let k0 = { let mut c = col.clone(); c.sort(); c.dedup(); c.len() };
        let k = u.len(); *col = nc; if k == k0 { return }
    }
}
pub fn canon(a: &Adj) -> Adj {
    fn rec(a: &Adj, mut col: Vec<u32>, best: &mut Option<Adj>) {
        refine(a, &mut col); let n = a.len();
        let mut cnt = vec![0; n]; for &c in &col { cnt[c as usize] += 1 }
        match (0..n).filter(|&c| cnt[c] > 1).min_by_key(|&c| (cnt[c], c)) {
            None => { let mut r = vec![0u32; n]; for v in 0..n { for w in 0..n { if a[v] >> w & 1 == 1 { r[col[v] as usize] |= 1 << col[w] } } } if best.as_ref().map_or(true, |b| r < *b) { *best = Some(r) } }
            Some(c) => {
                let mem: Vec<usize> = (0..n).filter(|&v| col[v] as usize == c).collect();
                let mut used: Vec<usize> = vec![];
                for &v in &mem {
                    // twins give the same result
                    if used.iter().any(|&w| a[v] & !(1 << w) == a[w] & !(1 << v)) { continue }
                    used.push(v);
                    let mut c2: Vec<u32> = col.iter().map(|x| 2 * x + 1).collect(); c2[v] -= 1;
                    let mut u = c2.clone(); u.sort(); u.dedup(); let c2 = c2.iter().map(|x| u.binary_search(x).unwrap() as u32).collect();
                    rec(a, c2, best)
                } } } }
    let mut b = None; rec(a, vec![0; a.len()], &mut b); b.unwrap()
}
#[derive(PartialEq, Clone, Copy, Debug)]
pub enum Red { Yes, No, Unknown }
/// Every graph of the exchange class is looked at. As soon as one simplifies, we continue with it: this is an equivalence.
pub fn reducible(g: &Graph, cap: usize) -> Red {
    let mut cur = simplify(g);
    'outer: loop {
        if cur.is_empty() { return Red::Yes }
        let m = ecount(&cur);
        let s = canon(&cur); let mut seen: HashSet<Adj> = HashSet::new(); seen.insert(s.clone()); let mut q = VecDeque::from([s]);
        while let Some(a) = q.pop_front() {
            let n = a.len(); let mut nb: Vec<Adj> = vec![];
            for x in 0..n { for y in x + 1..n { if a[x] >> y & 1 == 1 { for z in y + 1..n { if a[x] >> z & 1 == 1 && a[y] >> z & 1 == 1 {
                let mut b = a.clone(); if n >= 31 { return Red::Unknown }
                for (p, r) in [(x, y), (y, z), (x, z)] { b[p] &= !(1 << r); b[r] &= !(1 << p) }
                b.push(1 << x | 1 << y | 1 << z); for p in [x, y, z] { b[p] |= 1 << n } nb.push(b)
            } } } } }
            for w in 0..n { if a[w].count_ones() == 3 {
                let mut b = a.clone(); let t: Vec<usize> = (0..n).filter(|&x| a[w] >> x & 1 == 1).collect(); b[w] = 0;
                for &x in &t { b[x] &= !(1 << w); for &y in &t { if x != y { b[x] |= 1 << y } } } nb.push(b)
            } }
            for b in nb { let s = simplify_adj(b); if ecount(&s) < m { cur = s; continue 'outer }
                let c = canon(&s); if seen.len() < cap { if seen.insert(c.clone()) { q.push_back(c) } } else if !seen.contains(&c) { return Red::Unknown } }
        }
        return Red::No
    }
}

// ---------- plane graphs with rotation systems ----------
/// Darts 2e and 2e+1 are the ends of edge e. rot = next dart counterclockwise at the same vertex.
#[derive(Clone)]
pub struct Plane { pub at: Vec<usize>, pub rot: Vec<usize>, pub nv: usize }
impl Plane {
    pub fn edge() -> Plane { Plane { at: vec![0, 1], rot: vec![0, 1], nv: 2 } }
    pub fn m(&self) -> usize { self.at.len() / 2 }
    pub fn graph(&self) -> Graph { Graph { n: self.nv, e: (0..self.m()).map(|i| (self.at[2 * i], self.at[2 * i + 1])).collect() } }
    pub fn prev(&self, d: usize) -> usize { let mut x = d; while self.rot[x] != d { x = self.rot[x] } x }
    /// corners are named by the dart before them; the face through corner c as a list of corners
    pub fn face(&self, c: usize) -> Vec<usize> { let mut r = vec![]; let mut x = c; loop { r.push(x); x = self.rot[x] ^ 1; if x == c { return r } } }
    pub fn faces(&self) -> usize { let mut s = vec![false; self.at.len()]; let mut k = 0; for d in 0..self.at.len() { if !s[d] { k += 1; for x in self.face(d) { s[x] = true } } } k }
    pub fn ok(&self) -> bool { components(&self.graph()) == 1 && self.nv + self.faces() == self.m() + 2 }
    pub fn insert(&mut self, a: usize, b: usize) { assert!(a != b); let x = self.at.len(); self.at.push(self.at[a]); self.at.push(self.at[b]);
        self.rot.push(self.rot[a]); self.rot.push(self.rot[b]); self.rot[a] = x; self.rot[b] = x + 1 }
    pub fn pendant(&mut self, a: usize) -> usize { let x = self.at.len(); self.at.push(self.at[a]); self.at.push(self.nv); self.nv += 1; self.rot.push(self.rot[a]); self.rot.push(x + 1); self.rot[a] = x; x + 1 }
    fn drop_edge(&mut self, e: usize) { // the two darts must already be out of all rotations
        let l = self.m() - 1; for k in 0..2 { let (o, n) = (2 * l + k, 2 * e + k); if e != l { self.at[n] = self.at[o]; self.rot[n] = self.rot[o] } }
        self.at.truncate(2 * l); self.rot.truncate(2 * l);
        if e != l { for r in self.rot.iter_mut() { if *r >= 2 * l { *r = *r - 2 * l + 2 * e } } } }
    pub fn delete(&mut self, e: usize) { for d in [2 * e, 2 * e + 1] { let p = self.prev(d); self.rot[p] = self.rot[d]; self.rot[d] = d } self.drop_edge(e) }
    pub fn contract(&mut self, e: usize) { let (d, t) = (2 * e, 2 * e + 1); let (u, v) = (self.at[d], self.at[t]); assert!(u != v);
        let pd = self.prev(d); let pt = self.prev(t); let (nd, nt) = (self.rot[d], self.rot[t]);
        // rotation: pd, nt..pt, nd
        if pt == t && pd == d {} else if pt == t { self.rot[pd] = nd } else if pd == d { self.rot[pt] = nt } else { self.rot[pd] = nt; self.rot[pt] = nd }
        for x in self.at.iter_mut() { if *x == v { *x = u } } self.rot[d] = d; self.rot[t] = t; self.drop_edge(e); self.drop_vertex(v) }
    fn drop_vertex(&mut self, v: usize) { let l = self.nv - 1; for x in self.at.iter_mut() { if *x == l { *x = v } } self.nv = l }
    pub fn deg(&self, v: usize) -> usize { self.at.iter().filter(|&&x| x == v).count() }
    /// exchange of a triangular face for a star; c is a corner of the face
    pub fn delta_y(&mut self, c: usize) -> bool { let f = self.face(c); if f.len() != 3 { return false }
        let vs = [self.at[f[0]], self.at[f[1]], self.at[f[2]]]; if vs[0] == vs[1] || vs[1] == vs[2] || vs[0] == vs[2] { return false }
        let mut es: Vec<usize> = f.iter().map(|&x| self.rot[x] / 2).collect(); es.sort(); es.dedup(); if es.len() != 3 { return false }
        self.pendant(f[0]); let w = self.nv - 1;
        for k in 1..3 { let fc = self.face(f[k]); let b = *fc.iter().find(|&&x| self.at[x] == w).unwrap(); self.insert(f[k], b) }
        for &e in es.iter().rev() { self.delete(e) } true }
    pub fn y_delta(&mut self, w: usize) -> bool { let ds: Vec<usize> = (0..self.at.len()).filter(|&d| self.at[d] == w).collect(); if ds.len() != 3 { return false }
        let w1 = ds[0]; let d = [w1, self.rot[w1], self.rot[self.rot[w1]]]; let x: Vec<usize> = d.iter().map(|&k| self.at[k ^ 1]).collect();
        if x[0] == x[1] || x[1] == x[2] || x[0] == x[2] || x.contains(&w) { return false }
        for k in 0..3 { let a = self.prev(d[k] ^ 1); let b = d[(k + 1) % 3] ^ 1; self.insert(a, b) }
        let mut es: Vec<usize> = d.iter().map(|k| k / 2).collect(); es.sort(); for &e in es.iter().rev() { self.delete(e) } self.drop_vertex(w); true }
}
