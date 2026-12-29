// Used for: Proposition prop:values, rank 7, program A.
// Build and run: cargo build --release --offline; ./target/release/kappa7 7 0 end 1 OUT.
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
use crate::graphs::Pairs;

#[derive(Default, Debug, Clone)]
pub struct Stats { pub nodes: u64, pub leaves: u64, pub hint_yes: u64, pub full_yes: u64, pub full_no: u64, pub tri_tests: u64 , pub tri_no: u64}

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
pub fn first_cuts(g: u32, ps: &Pairs, perms: &[Vec<usize>]) -> Vec<(usize, u128)> {
    let n = ps.n; let nc = (1usize << (n - 1)) - 1; let full = (1usize << n) - 1;
    let auts: Vec<&Vec<usize>> = perms.iter().filter(|p| ps.map(g, p) == g).collect();
    let mut done = 0u128; let mut first = vec![];
    for s in 1..=nc { if done >> (s - 1) & 1 == 1 { continue; } first.push((s - 1, done));
        for p in &auts { let mut t = 0; for a in 0..n { if s >> a & 1 == 1 { t |= 1 << p[a]; } } if t > nc { t = full ^ t; } done |= 1 << (t - 1); } }
    first
}

pub struct Search<'a> {
    table: &'a [bool],
    ne: usize, r: usize, thr: i64, prune: bool,
    edges: Vec<(usize, usize)>, cuts: Vec<u64>,
    pub first: Vec<(usize, u128)>,
    allowed: u128,
    has: Vec<u128>,          // has[e]: the cuts that contain edge e
    pair: Vec<u128>, pair_known: Vec<bool>,
    tri_ok: Vec<u128>, tri_known: Vec<u128>,
    meet: Vec<Vec<u64>>, even: Vec<u64>, alive: Vec<Vec<u64>>,
    pub st: Stats, pub hist: Vec<u64>, pub out: Vec<String>,
}

impl<'a> Search<'a> {
    pub fn new(g: u32, ps: &Pairs, perms: &[Vec<usize>], thr: i64, prune: bool, table: &'a [bool]) -> Search<'a> {
        let n = ps.n; let r = n - 1;
        let edges: Vec<(usize, usize)> = (0..ps.pairs.len()).filter(|i| g >> i & 1 == 1).map(|i| ps.pairs[i]).collect();
        let ne = edges.len(); let nc = (1usize << r) - 1;
        let cuts: Vec<u64> = (1..=nc).map(|s| edges.iter().enumerate().fold(0u64, |c, (i, &(a, b))| if (s >> a ^ s >> b) & 1 == 1 { c | 1 << i } else { c })).collect();
        let first = first_cuts(g, ps, perms);
        let mut allowed = 0u128; for c in 0..nc { if !prune || cuts[c].count_ones() >= 2 { allowed |= 1 << c; } }
        let has = (0..ne).map(|e| (0..nc).filter(|&c| cuts[c] >> e & 1 == 1).fold(0u128, |m, c| m | 1 << c)).collect();
        let words = if ne < 6 { 1 } else { 1usize << (ne - 6) }; let bits = 1usize << ne;
        let mut even = vec![0u64; words]; for s in 0..bits { if s.count_ones() % 2 == 0 { even[s >> 6] |= 1 << (s & 63); } }
        let meet = cuts.iter().map(|&c| { let mut m = vec![0u64; words]; for s in 0..bits { if s as u64 & c != 0 { m[s >> 6] |= 1 << (s & 63); } } m }).collect();
        Search { table, ne, r, thr, prune, edges, cuts, first, allowed, has, pair: vec![0; nc], pair_known: vec![false; nc],
            tri_ok: vec![0; nc * nc], tri_known: vec![0; nc * nc], meet, even, alive: vec![vec![0; words]; 64],
            st: Stats::default(), hist: vec![0; 64], out: vec![] }
    }
    fn adjacency(&self, xs: &[usize], a: &mut [u64; 64]) {
        for (i, &x) in xs.iter().enumerate() { let mut c = self.cuts[x]; a[self.ne + i] = c;
            while c != 0 { a[c.trailing_zeros() as usize] |= 1 << (self.ne + i); c &= c - 1; } }
    }
    /// Is the graph on E(H) and the cuts xs a circle graph? hint is a chord word of the graph without the last cut.
    fn test(&mut self, xs: &[usize], hint: &Word) -> Option<Word> {
        let v = self.ne + xs.len() - 1; let t = self.cuts[xs[xs.len() - 1]];
        if hint.len > 0 { let mut r = None; if insertions(hint, v, t, &mut |z| { r = Some(*z); true }) { self.st.hint_yes += 1; return r; } }
        let mut a = [0u64; 64]; self.adjacency(xs, &mut a);
        let z = word_of(&a, v + 1);
        if z.is_some() { self.st.full_yes += 1; } else { self.st.full_no += 1; } z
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
    fn pairs_of(&mut self, a: usize) -> u128 {
        if !self.pair_known[a] {
            self.pair_known[a] = true; let mut m = 0u128;
            for b in 0..self.cuts.len() { if self.allowed >> b & 1 == 0 { continue; }
                let (x, y) = (self.cuts[a], self.cuts[b]);
                if x & !y == 0 || y & !x == 0 { continue; }
                if self.pair_known[b] && b != a { if self.pair[b] >> a & 1 == 1 { m |= 1 << b; } continue; }
                m |= 1 << b; }
            self.pair[a] = m;
        }
        self.pair[a]
    }
    /// The cuts in `of` that form a circle graph together with a and b.
    fn triples(&mut self, a: usize, b: usize, of: u128) -> u128 {
        let (a, b) = (a.min(b), a.max(b)); let k = a * self.cuts.len() + b;
        let mut m = of & !self.tri_known[k];
        while m != 0 { let c = m.trailing_zeros() as usize; m &= m - 1;
            self.st.tri_tests += 1;
            let ok = self.four(a, b, c, c); if !ok { self.st.tri_no += 1; }
            let mut t = [a, b, c]; t.sort();
            for (x, y, z) in [(t[0], t[1], t[2]), (t[0], t[2], t[1]), (t[1], t[2], t[0])] { let q = x * self.cuts.len() + y;
                self.tri_known[q] |= 1 << z; if ok { self.tri_ok[q] |= 1 << z; } }
        }
        self.tri_ok[k] & of
    }
    /// Forget the counts and the graphs found, so that the next part starts from zero.
    pub fn reset(&mut self) { self.st = Stats::default(); self.hist.iter_mut().for_each(|h| *h = 0); self.out.clear(); }
    pub fn largest(&self) -> usize { self.hist.iter().rposition(|&v| v > 0).unwrap_or(0) }
    pub fn run_first(&mut self, k: usize) {
        let (c0, before) = self.first[k];
        if self.allowed >> c0 & 1 == 0 { return; }
        let xs = [c0]; let w = self.test(&xs, &Word::empty()).unwrap();
        self.alive[1] = self.meet[c0].clone();
        let mut v = vec![c0]; let cand = self.allowed & !before & !(1u128 << c0);
        self.rec(&mut v, &w, cand);
    }
    /// The next cuts to branch on, or None when no set reached from here can give a result.
    fn choose(&self, xs: &[usize], list: u128) -> Option<u128> {
        let d = xs.len();
        if d + (list.count_ones() as usize) < self.ne { return None; }
        let mut chosen = 0u128; for &x in xs { chosen |= 1 << x; }
        let mut best = list; let mut size = u32::MAX;
        for p in 0..self.ne {
            let hp = self.has[p]; let have = (hp & chosen).count_ones(); 
            if have < 2 { let o = hp & list; let c = o.count_ones(); if have + c < 2 { return None; }
                let c = c - (1 - have); if c < size { size = c; best = o; } }
            for q in 0..self.ne { if q == p { continue; }
                let s = hp & !self.has[q];
                if s & chosen == 0 { let o = s & list; let c = o.count_ones(); if c == 0 { return None; } if c < size { size = c; best = o; } }
            }
        }
        // The cuts must span the whole cut space, or the rank is smaller than r.
        let mut basis = [0usize; 8]; let mut rank = 0; let mut m = chosen | list;
        while m != 0 && rank < self.r { let mut s = m.trailing_zeros() as usize + 1; m &= m - 1;
            while s != 0 { let t = s.trailing_zeros() as usize; if basis[t] == 0 { basis[t] = s; rank += 1; break; } s ^= basis[t]; } }
        if rank < self.r { return None; }
        // Greedy colouring: cuts of one colour are pairwise incompatible, so at most one of each colour can be added.
        let need = self.ne.saturating_sub(d); let mut colours = 0; let mut rest = list;
        while rest != 0 && colours < need { colours += 1; let mut m = rest;
            while m != 0 { let c = m.trailing_zeros() as usize; m &= !(1u128 << c); rest &= !(1u128 << c); if self.pair_known[c] { m &= !self.pair[c]; } else { m = 0; } } }
        if colours < need { return None; }
        Some(best)
    }
    fn rec(&mut self, xs: &mut Vec<usize>, hint: &Word, cand: u128) {
        self.st.nodes += 1; let d = xs.len(); let last = xs[d - 1];
        let mut list = cand & self.pairs_of(last);
        if self.prune { if self.choose(xs, list).is_none() { return; } let mut m = list; while m != 0 { let c = m.trailing_zeros() as usize; m &= m - 1; self.pairs_of(c); } }
        for i in 0..d - 1 { list = self.triples(xs[i], last, list); }
        if self.prune && self.choose(xs, list).is_none() { return; }
        let mut m = list; while m != 0 { let c = m.trailing_zeros() as usize; m &= m - 1;
            'pairs: for i in 1..d - 1 { for j in 0..i { if !self.four(xs[j], xs[i], last, c) { list &= !(1u128 << c); break 'pairs; } } } }
        if self.prune && self.choose(xs, list).is_none() { return; }
        // For graphs H with few edges it pays to test every candidate now; for the others only those that are branched on.
        let lazy = self.prune && self.ne > self.r + 1;
        let mut words: Vec<(usize, Word)> = Vec::new();
        let mut m = if lazy { 0 } else { list }; while m != 0 { let c = m.trailing_zeros() as usize; m &= m - 1;
            xs.push(c); if let Some(w) = self.test(xs, hint) { words.push((c, w)); } else { list &= !(1u128 << c); } xs.pop(); }
        let mut branch = list;
        if self.prune { match self.choose(xs, list) { None => return, Some(b) => branch = b } }
        if d >= self.ne { self.evaluate(xs); }
        let mut rest = list; 
        let mut todo = branch;
        // `branch` can be smaller than `list`, so the word is looked up by its cut and not by its position.
        while todo != 0 { let c = todo.trailing_zeros() as usize; todo &= todo - 1;
            if self.prune { if self.choose(xs, rest).is_none() { break; } }
            else if d + (rest.count_ones() as usize) < self.ne { break; }
            rest &= !(1u128 << c);
            let word = if lazy { xs.push(c); let w = self.test(xs, hint); xs.pop(); match w { Some(w) => w, None => continue } } else { words.iter().find(|w| w.0 == c).expect("every cut in `list` has a word here").1 };
            let (lo, hi) = self.alive.split_at_mut(d + 1);
            for ((z, a), b) in hi[0].iter_mut().zip(&lo[d]).zip(&self.meet[c]) { *z = a & b; }
            xs.push(c); self.rec(xs, &word, rest); xs.pop();
        }
    }
    fn evaluate(&mut self, xs: &[usize]) {
        let mut a = [0u64; 64]; self.adjacency(xs, &mut a);
        let reduced = (0..self.ne).all(|p| (0..self.ne).all(|q| p == q || a[p] & !a[q] != 0));
        if self.prune && !reduced { return; }
        self.st.leaves += 1;
        let (mut e, mut t) = (0i64, 0i64);
        for (x, y) in self.alive[xs.len()].iter().zip(&self.even) { e += (x & y).count_ones() as i64; t += x.count_ones() as i64; }
        let f = 2 * e - t; self.hist[f.unsigned_abs() as usize] += 1;
        if f.abs() >= self.thr && reduced {
            let l: Vec<usize> = xs.iter().map(|x| x + 1).collect();
            // The chord word is found again from the start and checked chord by chord, as evidence for the reader.
            let n = self.ne + xs.len(); let w = word_of(&a, n).expect("a set that passed the test has no chord diagram"); assert!(word_is_right(&w, &a, n));
            // Letters A, B, ... stand for the edges of H in order, then for the cuts in the order of xs.
            let word: String = w.w[..w.len].iter().map(|&c| (b'A' + c) as char).collect();
            self.out.push(format!("{} {} {} {:?} ; {:?} ; {}", f, self.ne, xs.len(), self.edges, l, word)); }
    }
}
