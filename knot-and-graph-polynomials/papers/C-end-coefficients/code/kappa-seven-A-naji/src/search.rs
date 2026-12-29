// Used for: Proposition prop:values, rank 7, program A with Naji's equations.
// Build and run: cargo build --release --offline.
//! The search for one graph H. One class of the vertices of Gamma is the edge set of H, and each vertex of the other
//! class is a cut of H, that is, the set of edges between a set of points and the other points. The search adds cuts
//! one at a time and keeps only sets that still give a circle graph and in which no cut contains another one.
//!
//! With `prune` the search looks only for graphs with |f| > kappa(r-1). Such a graph can be taken to have
//! * rank exactly r, so the cuts span the whole cut space of H;
//! * no vertex with a single neighbour, because removing that neighbour u and everything adjacent to u changes f
//!   only in sign and lowers the rank, so |f| would be at most kappa(r-1);
//! * no neighbourhood inside another one of the same class ("reduced").
//! `choose` gives up on a set of cuts as soon as the cuts that can still be added are not enough for these conditions.
use crate::circle::*;
use crate::graphs::{symmetries, Pairs};
use crate::bits::Set;
use crate::naji::is_circle;

#[derive(Default, Debug, Clone)]
pub struct Stats { pub nodes: u64, pub leaves: u64, pub yes: u64, pub no: u64 }

/// Processor time used by this process, in seconds. A paused process does not use any.
pub fn cpu_seconds() -> f64 {
    #[repr(C)] struct Time { s: i64, ns: i64 }
    extern "C" { fn clock_gettime(clock: i32, t: *mut Time) -> i32; }
    let mut t = Time { s: 0, ns: 0 };
    // Clock 2 is CLOCK_PROCESS_CPUTIME_ID on Linux.
    unsafe { clock_gettime(2, &mut t); }
    t.s as f64 + t.ns as f64 * 1e-9
}

/// One cut from each class of cuts that the symmetries of H carry into each other, together with the cuts of all
/// earlier classes. A set of cuts is searched under the first class that it meets, so the earlier cuts are left out.
pub fn first_cuts(g: u64, ps: &Pairs) -> Vec<(usize, Set)> {
    let n = ps.n; let nc = (1usize << (n - 1)) - 1; let full = (1usize << n) - 1;
    let auts = symmetries(ps, g);
    let mut done = Set::EMPTY; let mut first = vec![];
    for s in 1..=nc { if done.has(s - 1) { continue; } first.push((s - 1, done));
        for p in &auts { let mut t = 0; for a in 0..n { if s >> a & 1 == 1 { t |= 1 << p[a]; } } if t > nc { t = full ^ t; } done.add(t - 1); } }
    first
}

/// The independence polynomial at -1 of the graph on the vertex set `left`: f(G) = f(G - v) - f(G - v - N(v)).
/// A vertex without neighbours gives 0. If p has the single neighbour u, then f(G - u) = 0.
fn independence(a: &[u64; 64], left: u64) -> i64 {
    if left == 0 { return 1; }
    let (mut v, mut most) = (0, 0); let mut m = left;
    while m != 0 { let p = m.trailing_zeros() as usize; m &= m - 1; let d = (a[p] & left).count_ones();
        if d == 0 { return 0; }
        if d == 1 { let u = (a[p] & left).trailing_zeros() as usize; return -independence(a, left & !(1 << u) & !a[u]); }
        if d > most { most = d; v = p; } }
    let rest = left & !(1 << v);
    independence(a, rest) - independence(a, rest & !a[v])
}

pub struct Search<'a> {
    table: &'a [bool],
    ne: usize, r: usize, thr: i64, prune: bool,
    pub compare: bool,       // answer every question about circle graphs with both tests and stop if they differ
    edges: Vec<(usize, usize)>, cuts: Vec<u64>,
    pub first: Vec<(usize, Set)>,
    pub share: (u64, u64), seen: u64,   // search only every share.1-th set of three cuts, starting with number share.0
    allowed: Set,
    has: Vec<Set>,          // has[e]: the cuts that contain edge e
    pair: Vec<Set>, pair_known: Vec<bool>,
    tri_ok: Vec<Set>, tri_known: Vec<Set>,
    pub st: Stats, pub hist: Vec<u64>, pub out: Vec<String>,
}

impl<'a> Search<'a> {
    pub fn new(g: u64, ps: &Pairs, thr: i64, prune: bool, table: &'a [bool]) -> Search<'a> {
        let n = ps.n; let r = n - 1;
        let edges: Vec<(usize, usize)> = (0..ps.pairs.len()).filter(|i| g >> i & 1 == 1).map(|i| ps.pairs[i]).collect();
        let ne = edges.len(); let nc = (1usize << r) - 1;
        let cuts: Vec<u64> = (1..=nc).map(|s| edges.iter().enumerate().fold(0u64, |c, (i, &(a, b))| if (s >> a ^ s >> b) & 1 == 1 { c | 1 << i } else { c })).collect();
        let first = first_cuts(g, ps);
        let mut allowed = Set::EMPTY; for c in 0..nc { if !prune || cuts[c].count_ones() >= 2 { allowed.add(c); } }
        let has = (0..ne).map(|e| (0..nc).filter(|&c| cuts[c] >> e & 1 == 1).fold(Set::EMPTY, |m, c| m | Set::one(c))).collect();
        Search { table, ne, r, thr, prune, compare: std::env::var_os("KAPPA_COMPARE").is_some(), edges, cuts, first, share: (0, 1), seen: 0, allowed, has, pair: vec![Set::EMPTY; nc], pair_known: vec![false; nc],
            tri_ok: vec![Set::EMPTY; nc * nc], tri_known: vec![Set::EMPTY; nc * nc],
            st: Stats::default(), hist: vec![0; 256], out: vec![] }
    }
    fn adjacency(&self, xs: &[usize], a: &mut [u64; 64]) {
        for (i, &x) in xs.iter().enumerate() { let mut c = self.cuts[x]; a[self.ne + i] = c;
            while c != 0 { a[c.trailing_zeros() as usize] |= 1 << (self.ne + i); c &= c - 1; } }
    }
    /// Is the graph on E(H) and the cuts xs a circle graph?
    fn test(&mut self, xs: &[usize]) -> bool {
        let n = self.ne + xs.len(); let mut a = [0u64; 64]; self.adjacency(xs, &mut a);
        let yes = is_circle(&a, n);
        if self.compare { assert_eq!(yes, word_of(&a, n).is_some(), "the two tests for circle graphs disagree"); }
        if yes { self.st.yes += 1; } else { self.st.no += 1; } yes
    }
    /// The set of patterns of four cuts, as in `table_of_four`.
    #[inline]
    fn four(&self, a: usize, b: usize, c: usize, d: usize) -> bool {
        let e = if self.ne == 64 { !0 } else { (1u64 << self.ne) - 1 };
        let (a, b, c, d) = (self.cuts[a], self.cuts[b], self.cuts[c], self.cuts[d]);
        let ab = [e & !a & !b, a & !b, b & !a, a & b]; let cd = [!c & !d, c & !d, d & !c, c & d];
        let mut s = 0u32; for i in 0..4 { for j in 0..4 { s |= ((ab[i] & cd[j] != 0) as u32) << (4 * j + i); } }
        self.table[(s >> 1) as usize]
    }
    fn pairs_of(&mut self, a: usize) -> Set {
        if !self.pair_known[a] {
            self.pair_known[a] = true; let mut m = Set::EMPTY;
            for b in 0..self.cuts.len() { if !self.allowed.has(b) { continue; }
                let (x, y) = (self.cuts[a], self.cuts[b]);
                if x & !y == 0 || y & !x == 0 { continue; }
                if self.pair_known[b] && b != a { if self.pair[b].has(a) { m.add(b); } continue; }
                m.add(b); }
            self.pair[a] = m;
        }
        self.pair[a]
    }
    /// The cuts in `of` that form a circle graph together with a and b.
    fn triples(&mut self, a: usize, b: usize, of: Set) -> Set {
        let (a, b) = (a.min(b), a.max(b)); let k = a * self.cuts.len() + b;
        for c in of & !self.tri_known[k] {
            let ok = self.four(a, b, c, c);
            let mut t = [a, b, c]; t.sort();
            for (x, y, z) in [(t[0], t[1], t[2]), (t[0], t[2], t[1]), (t[1], t[2], t[0])] { let q = x * self.cuts.len() + y;
                self.tri_known[q].add(z); if ok { self.tri_ok[q].add(z); } }
        }
        self.tri_ok[k] & of
    }
    /// Forget the counts and the graphs found, so that the next part starts from zero.
    pub fn reset(&mut self) { self.st = Stats::default(); self.seen = 0; self.hist.iter_mut().for_each(|h| *h = 0); self.out.clear(); }
    pub fn largest(&self) -> usize { self.hist.iter().rposition(|&v| v > 0).unwrap_or(0) }
    pub fn run_first(&mut self, k: usize) {
        let (c0, before) = self.first[k];
        if !self.allowed.has(c0) { return; }
        let mut v = vec![c0]; let cand = self.allowed & !before & !Set::one(c0);
        self.rec(&mut v, cand);
    }
    /// The next cuts to branch on, or None when no set reached from here can give a result.
    fn choose(&self, xs: &[usize], list: Set) -> Option<Set> {
        let d = xs.len();
        if d + (list.size() as usize) < self.ne { return None; }
        let mut chosen = Set::EMPTY; for &x in xs { chosen.add(x); }
        let mut best = list; let mut size = u32::MAX;
        for p in 0..self.ne {
            let hp = self.has[p]; let have = (hp & chosen).size(); 
            if have < 2 { let o = hp & list; let c = o.size(); if have + c < 2 { return None; }
                let c = c - (1 - have); if c < size { size = c; best = o; } }
            for q in 0..self.ne { if q == p { continue; }
                let s = hp & !self.has[q];
                if (s & chosen).is_empty() { let o = s & list; let c = o.size(); if c == 0 { return None; } if c < size { size = c; best = o; } }
            }
        }
        // The cuts must span the whole cut space, or the rank is smaller than r.
        let mut basis = [0usize; 8]; let mut rank = 0; let mut m = chosen | list;
        while rank < self.r { let Some(c) = m.next() else { break }; let mut s = c + 1;
            while s != 0 { let t = s.trailing_zeros() as usize; if basis[t] == 0 { basis[t] = s; rank += 1; break; } s ^= basis[t]; } }
        if rank < self.r { return None; }
        // Greedy colouring: cuts of one colour are pairwise incompatible, so at most one of each colour can be added.
        let need = self.ne.saturating_sub(d); let mut colours = 0; let mut rest = list;
        while !rest.is_empty() && colours < need { colours += 1; let mut m = rest;
            while let Some(c) = m.next() { rest.remove(c); if self.pair_known[c] { m &= !self.pair[c]; } else { m = Set::EMPTY; } } }
        if colours < need { return None; }
        Some(best)
    }
    fn rec(&mut self, xs: &mut Vec<usize>, cand: Set) {
        if self.prune && xs.len() == 3 { self.seen += 1; if (self.seen - 1) % self.share.1 != self.share.0 { return; } }
        self.st.nodes += 1; let d = xs.len(); let last = xs[d - 1];
        let mut list = cand & self.pairs_of(last);
        if self.prune { if self.choose(xs, list).is_none() { return; } for c in list { self.pairs_of(c); } }
        for i in 0..d - 1 { list = self.triples(xs[i], last, list); }
        if self.prune && self.choose(xs, list).is_none() { return; }
        for c in list {
            'pairs: for i in 1..d - 1 { for j in 0..i { if !self.four(xs[j], xs[i], last, c) { list.remove(c); break 'pairs; } } } }
        if self.prune && self.choose(xs, list).is_none() { return; }
        // For graphs H with few edges it pays to test every candidate now; for the others only those that are branched on.
        let lazy = self.prune && self.ne > self.r + 1;
        for c in if lazy { Set::EMPTY } else { list } {
            xs.push(c); if !self.test(xs) { list.remove(c); } xs.pop(); }
        let mut branch = list;
        if self.prune { match self.choose(xs, list) { None => return, Some(b) => branch = b } }
        if d >= self.ne { self.evaluate(xs); }
        let mut rest = list; 
        for c in branch {
            if self.prune { if self.choose(xs, rest).is_none() { break; } }
            else if d + (rest.size() as usize) < self.ne { break; }
            rest.remove(c);
            xs.push(c); if !lazy || self.test(xs) { self.rec(xs, rest); } xs.pop();
        }
    }
    fn evaluate(&mut self, xs: &[usize]) {
        let mut a = [0u64; 64]; self.adjacency(xs, &mut a);
        let reduced = (0..self.ne).all(|p| (0..self.ne).all(|q| p == q || a[p] & !a[q] != 0));
        if self.prune && !reduced { return; }
        self.st.leaves += 1;
        let n = self.ne + xs.len(); let f = independence(&a, if n == 64 { !0 } else { (1 << n) - 1 }); self.hist[f.unsigned_abs() as usize] += 1;
        if f.abs() >= self.thr && reduced {
            let l: Vec<usize> = xs.iter().map(|x| x + 1).collect();
            // The chord word is found again from the start and checked chord by chord, as evidence for the reader.
            let n = self.ne + xs.len(); let w = word_of(&a, n).expect("a set that passed the test has no chord diagram"); assert!(word_is_right(&w, &a, n));
            // Letters A, B, ... stand for the edges of H in order, then for the cuts in the order of xs.
            let word: String = w.w[..w.len].iter().map(|&c| (b'A' + c) as char).collect();
            self.out.push(format!("{} {} {} {:?} ; {:?} ; {}", f, self.ne, xs.len(), self.edges, l, word)); }
    }
}
