// Tests the rules T1, T2, A (two parts), B, C of PRUNING-RULES.md one by one. Own code.
// usage: r19_rules R nmin nmax threads
// For every system Y of n disjoint chords (up to rotation and reflection) all sets X are listed that give a reduced graph of rank R with all degrees >= 2
// and |X| >= n: first with no rule, then with each single rule, then with all. Compared per system: number of sets and a sum of hash values.
use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex, Arc};
const W: usize = 7;
// Control: with a fifth argument 1 every bound is made too strong by one, and the comparison must then show differences.
static STRONG: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(0);
fn strong() -> i64 { STRONG.load(Ordering::Relaxed) }
type S = [u64; W];
fn and(a: &S, b: &S) -> S { let mut c = *a; for i in 0..W { c[i] &= b[i]; } c }
fn cnt(a: &S) -> usize { a.iter().map(|x| x.count_ones() as usize).sum() }
fn has(a: &S, i: usize) -> bool { a[i >> 6] >> (i & 63) & 1 == 1 }
fn put(a: &mut S, i: usize) { a[i >> 6] |= 1 << (i & 63) }
fn del(a: &mut S, i: usize) { a[i >> 6] &= !(1 << (i & 63)) }
#[derive(Clone, Copy, Default)]
struct Rules { t1: bool, t2: bool, a1: bool, a2: bool, b: bool, c: bool }
struct Tree { n: usize, pt: Vec<usize>, side: Vec<Vec<bool>>, ends: Vec<(usize, usize)>, deg: Vec<usize> }
fn tree(mate: &[usize]) -> Tree {
    let l = mate.len(); let n = l / 2;
    // arc i lies just before end i. A chord (i<j) separates arcs i+1..=j from the rest.
    let ch: Vec<(usize, usize)> = (0..l).filter(|&i| mate[i] > i).map(|i| (i, mate[i])).collect();
    let side: Vec<Vec<bool>> = ch.iter().map(|&(i, j)| (0..l).map(|a| i < a && a <= j).collect()).collect();
    // two arcs lie in one region if no chord separates them
    let mut pt = vec![usize::MAX; l]; let mut k = 0;
    for a in 0..l { if pt[a] == usize::MAX { for b in a..l { if side.iter().all(|s| s[a] == s[b]) { pt[b] = k; } } k += 1; } }
    assert!(k == n + 1);
    // a chord (i,j) lies between the regions of the arcs i and i+1
    let ends: Vec<(usize, usize)> = ch.iter().map(|&(i, _)| (pt[i], pt[(i + 1) % l])).collect();
    let mut deg = vec![0; n + 1]; for &(u, v) in &ends { deg[u] += 1; deg[v] += 1; }
    Tree { n, pt, side, ends, deg }
}
fn t1_excludes(t: &Tree) -> bool { t.ends.iter().any(|&(u, v)| (t.deg[u] == 1 && t.deg[v] == 2) || (t.deg[v] == 1 && t.deg[u] == 2)) }
fn t2_excludes(t: &Tree, r: usize) -> bool {
    let d = t.deg.iter().filter(|&&x| x >= 3).count() as i64; let (r, n) = (r as i64, t.n as i64);
    3 * r - 3 * std::cmp::max(1, n + 1 - r - d) - strong() < n
}
struct Run<'a> { t: &'a Tree, r: usize, rules: Rules, pairs: Vec<(usize, usize)>, nb: Vec<u32>, comp: Vec<S>, cond: Vec<S>, usable: S,
    chosen: Vec<usize>, count: u64, hash: u64, maxf: i64, nodes: u64, fired: [u64; 3], want_f: bool, sizes: [u64; 40] }
fn f(rows: &[u32], y: u32) -> i64 {
    if rows.is_empty() { return if y == 0 { 1 } else { 0 }; }
    let x = rows[0] & y; if x == 0 { return 0; }
    f(&rows[1..], y) - f(&rows[1..], y & !x)
}
impl<'a> Run<'a> {
    fn new(t: &'a Tree, r: usize, rules: Rules, want_f: bool) -> Self {
        let l = 2 * t.n; let mut pairs = vec![]; let mut nb = vec![];
        for i in 0..l { for j in i + 1..l { pairs.push((i, j)); let mut m = 0u32; for e in 0..t.n { if t.side[e][i] != t.side[e][j] { m |= 1 << e; } } nb.push(m); } }
        let p = pairs.len(); assert!(p <= 64 * W);
        let mut usable = [0; W]; for x in 0..p { if nb[x].count_ones() >= 2 { put(&mut usable, x); } }
        let mut comp = vec![[0; W]; p];
        for x in 0..p { for y in 0..p { if x == y { continue; }
            let ((a, b), (c, d)) = (pairs[x], pairs[y]);
            let cross = (a < c && c < b && b < d) || (c < a && a < d && d < b);
            if !cross && nb[x] & !nb[y] != 0 && nb[y] & !nb[x] != 0 { put(&mut comp[x], y); } } }
        let mut cond = vec![];
        for e in 0..t.n { for g in 0..t.n { if e == g { continue; }
            let (a, b) = (t.ends[e], t.ends[g]); let near = a.0 == b.0 || a.0 == b.1 || a.1 == b.0 || a.1 == b.1;
            if rules.c && !near { continue; }
            let mut s = [0; W]; for x in 0..p { if has(&usable, x) && nb[x] >> e & 1 == 1 && nb[x] >> g & 1 == 0 { put(&mut s, x); } }
            cond.push(s); } }
        Run { t, r, rules, pairs, nb, comp, cond, usable, chosen: vec![], count: 0, hash: 0, maxf: 0, nodes: 0, fired: [0; 3], want_f, sizes: [0; 40] }
    }
    fn report(&mut self) {
        let rows: Vec<u32> = self.chosen.iter().map(|&x| self.nb[x]).collect();
        // independent final test of everything that is asked of a graph in L(R)
        let n = self.t.n; let mut col = vec![0u64; n];
        for (i, r) in rows.iter().enumerate() { for e in 0..n { if r >> e & 1 == 1 { col[e] |= 1 << i; } } }
        for e in 0..n { if col[e].count_ones() < 2 { assert!(!self.rules.c); return; }
            for g in 0..n { if e != g && col[e] & !col[g] == 0 { panic!("not reduced") } } }
        let mut b = rows.clone(); let mut rk = 0; while let Some(x) = b.pop() { if x != 0 { rk += 1; let low = x & x.wrapping_neg(); for y in b.iter_mut() { if *y & low != 0 { *y ^= x; } } } }
        assert!(rk == self.r);
        let mut s = self.chosen.clone(); s.sort(); let mut h = 0xcbf29ce484222325u64; for x in s { h = (h ^ (x as u64 + 1)).wrapping_mul(0x100000001b3); h ^= h >> 29; }
        self.count += 1; self.hash = self.hash.wrapping_add(h); self.sizes[rows.len()] += 1;
        if self.want_f { let v = f(&rows, (1u32 << n) - 1).abs(); self.maxf = self.maxf.max(v); }
    }
    fn pruned(&mut self, part: &[usize], rank: usize) -> bool {
        let (n, r) = (self.t.n as i64, self.r as i64);
        let mut size = vec![0i64; n as usize + 1]; let mut narrow = vec![false; n as usize + 1];
        for q in 0..=n as usize { size[part[q]] += 1; narrow[part[q]] |= self.t.deg[q] <= 2; }
        if rank < self.r {
            let (mut a, mut c, mut d, mut p) = (0i64, 0i64, 0i64, 0i64);
            for q in 0..=n as usize { match (size[q], narrow[q]) { (1, true) => a += 1, (1, false) => d += 1, (2, true) => c += 1, (2, false) => p += 1, _ => {} } }
            if self.rules.a1 && std::cmp::max((a + c + 1) / 2, (2 * a + c + 2) / 3) + strong() > r - rank as i64 { self.fired[0] += 1; return true; }
            if self.rules.a2 && 3 * r - 3 * (n + 1 - r - d) + p - strong() < n { self.fired[1] += 1; return true; }
        } else if self.rules.b {
            let mut most = 0;
            for q in 0..=n as usize { if size[q] == 2 { most += 1; } else if size[q] > 2 {
                let arcs: Vec<usize> = (0..2 * self.t.n).filter(|&i| part[self.t.pt[i]] == q).collect(); let k = arcs.len();
                let mut t = 0; for i in 0..k { let (x, y) = (arcs[i].min(arcs[(i + 1) % k]), arcs[i].max(arcs[(i + 1) % k])); if has(&self.usable, self.index(x, y)) { t += 1; } }
                most += std::cmp::min(3 * size[q] - 6, k as i64 - 3 + t); } }
            if most - strong() < n { self.fired[2] += 1; return true; }
        }
        false
    }
    fn index(&self, i: usize, j: usize) -> usize { let l = 2 * self.t.n; i * l - i * (i + 1) / 2 + j - i - 1 }
    fn go(&mut self, mut cand: S, part: Vec<usize>, rank: usize, open: Vec<usize>) {
        self.nodes += 1;
        if !open.is_empty() && self.pruned(&part, rank) { return; }
        if open.is_empty() && rank == self.r && self.chosen.len() >= self.t.n { self.report(); }
        loop {
            let left = cnt(&cand); if left == 0 || self.chosen.len() + left < self.t.n { return; }
            let mut from = cand; let mut best = usize::MAX;
            for &o in &open { let s = and(&self.cond[o], &cand); let k = cnt(&s); if k == 0 { return; } if k < best { best = k; from = s; } }
            let x = (0..W).find(|&k| from[k] != 0).map(|k| 64 * k + from[k].trailing_zeros() as usize).unwrap();
            del(&mut cand, x);
            let (u, v) = (part[self.t.pt[self.pairs[x].0]], part[self.t.pt[self.pairs[x].1]]);
            if u != v && rank == self.r { continue; }
            let next = and(&cand, &self.comp[x]); let mut p2 = part.clone(); if u != v { for q in p2.iter_mut() { if *q == v { *q = u; } } }
            let o2: Vec<usize> = open.iter().cloned().filter(|&o| !has(&self.cond[o], x)).collect();
            self.chosen.push(x); self.go(next, p2, rank + (u != v) as usize, o2); self.chosen.pop();
        }
    }
    fn run(&mut self) { let c = self.usable; let p = (0..=self.t.n).collect(); let o = (0..self.cond.len()).collect(); self.go(c, p, 0, o); }
}
fn systems(n: usize) -> Vec<Vec<usize>> {
    fn rec(i: usize, l: usize, open: &mut Vec<usize>, mate: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if i == l { let step: Vec<usize> = (0..l).map(|q| (mate[q] + l - q) % l).collect(); let back: Vec<usize> = (0..l).map(|q| l - step[(l - q) % l]).collect();
            for s in [&step, &back] { for t in 0..l { for q in 0..l { let y = s[(q + t) % l]; if y < step[q] { return; } if y > step[q] { break; } } } }
            out.push(mate.clone()); return; }
        if open.len() < l - i { open.push(i); rec(i + 1, l, open, mate, out); open.pop(); }
        if let Some(j) = open.pop() { mate[i] = j; mate[j] = i; rec(i + 1, l, open, mate, out); open.push(j); }
    }
    let mut out = vec![]; rec(0, 2 * n, &mut vec![], &mut vec![0; 2 * n], &mut out); out
}
fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let (r, n0, n1, th) = (a[0], a[1], a[2], a[3]);
    let z = Rules::default(); if a.len() > 4 { STRONG.store(a[4] as i64, Ordering::Relaxed); }
    let sets = [("none", z), ("T1", Rules { t1: true, ..z }), ("T2", Rules { t2: true, ..z }), ("A joins", Rules { a1: true, ..z }), ("A size", Rules { a2: true, ..z }),
        ("B", Rules { b: true, ..z }), ("C", Rules { c: true, ..z }), ("all", Rules { t1: true, t2: true, a1: true, a2: true, b: true, c: true })];
    for n in n0..=n1 {
        let sys = Arc::new(systems(n)); let next = Arc::new(AtomicUsize::new(0));
        let tot = Arc::new(Mutex::new((vec![(0u64, 0u64, 0u64, 0u64, 0u64); sets.len()], 0i64, 0u64, [0u64; 40]))); // sets, nodes, fired, left-out systems, differing systems
        let hs: Vec<_> = (0..th).map(|_| { let (sys, next, tot) = (sys.clone(), next.clone(), tot.clone());
            std::thread::spawn(move || loop { let i = next.fetch_add(1, Ordering::SeqCst); if i >= sys.len() { break; }
                let t = tree(&sys[i]); let mut base = (0, 0);
                for (k, (_, ru)) in sets.iter().enumerate() {
                    let out = (ru.t1 && t1_excludes(&t)) || (ru.t2 && t2_excludes(&t, r));
                    let mut run = Run::new(&t, r, *ru, k == 0); if !out { run.run(); }
                    if k == 0 { base = (run.count, run.hash); }
                    let mut g = tot.lock().unwrap(); let e = &mut g.0[k]; e.0 += run.count; e.1 += run.nodes; e.2 += run.fired.iter().sum::<u64>(); e.3 += out as u64; e.4 += ((run.count, run.hash) != base) as u64;
                    if k == 0 { g.1 = g.1.max(run.maxf); for q in 0..40 { g.3[q] += run.sizes[q]; } }
                } }) }).collect();
        for h in hs { h.join().unwrap(); }
        let g = tot.lock().unwrap();
        println!("R={r} n={n}: {} chord systems; sets X without rules {}, largest |f| {}, by |X|: {:?}", sys.len(), g.0[0].0, g.1, g.3.iter().enumerate().filter(|x| *x.1 > 0).collect::<Vec<_>>());
        for (k, (name, _)) in sets.iter().enumerate() { let e = g.0[k]; println!("   rule {name:8} sets {:10} steps {:12} cut {:10} times, {:6} systems left out, systems with a different result: {}", e.0, e.1, e.2, e.3, e.4); }
    }
}
