// Used for: Proposition prop:values, ranks 2 to 6 (second program).
// Build and run: cargo build --release --offline; ./target/release/t3d_kappa RANK SMALLEST_F THREADS.
//! Second, independent computation of kappa(r): the largest |f| over bipartite circle graphs whose
//! biadjacency matrix has rank at most r over the field with two elements.
//!
//! Differences from T3c_kappa:
//! * The fixed class (the edge set of a simple connected graph H on r+1 points) is the SMALLER class.
//!   Cuts of H are added without an upper limit on their number, and only sets with at least |H| cuts count.
//! * f is computed as a signed count of the edge sets S of H that meet every chosen cut. The family of
//!   those S is kept as a bit set, so f is a difference of two population counts.
//! * "Circle graph" is decided only by an exhaustive search for a chord diagram, one connected component at
//!   a time. Naji's equations and matroid planarity are not used.
//!
//! Usage: t3d_kappa r THRESHOLD THREADS [STRIDE OFFSET]
//! STRIDE and OFFSET select every STRIDE-th task, to estimate the time of a full run.
use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::Mutex;
use std::time::Instant;

const MAXW: usize = 80;
#[derive(Clone, Copy)]
struct Word { len: usize, w: [u8; MAXW], set: u64 }
impl Word { fn empty() -> Word { Word { len: 0, w: [0; MAXW], set: 0 } } }

/// Calls `go` with every word obtained by inserting chord v so that it crosses exactly the chords in t.
fn insertions(w: &Word, v: usize, t: u64, go: &mut dyn FnMut(&Word) -> bool) -> bool {
    let l = w.len; let mut p = [0u64; MAXW + 1];
    for i in 0..l { p[i + 1] = p[i] ^ (1u64 << w.w[i]); }
    // Gap l is the same gap as gap 0 on the circle, so it is left out unless the word is empty.
    let top = if l == 0 { 1 } else { l };
    for i in 0..top { let want = p[i] ^ t; for j in i..top { if p[j] == want {
        let mut z = Word { len: l + 2, w: [0; MAXW], set: w.set | 1 << v };
        z.w[..i].copy_from_slice(&w.w[..i]); z.w[i] = v as u8;
        z.w[i + 1..j + 1].copy_from_slice(&w.w[i..j]); z.w[j + 1] = v as u8;
        z.w[j + 2..l + 2].copy_from_slice(&w.w[j..l]);
        if go(&z) { return true; }
    }}}
    false
}

/// Exhaustive search for a chord diagram of the connected graph on the vertex set comp.
fn diagram(adj: &[u64], comp: u64) -> Option<Word> {
    let mut order = vec![]; let mut placed = 0u64;
    let mut rest = comp;
    while rest != 0 {
        let (mut best, mut key) = (0usize, (0u32, 0u32)); let mut first = true; let mut m = rest;
        while m != 0 { let v = m.trailing_zeros() as usize; m &= m - 1;
            let k = ((adj[v] & placed).count_ones(), adj[v].count_ones());
            if first || k > key { best = v; key = k; first = false; } }
        order.push(best); placed |= 1 << best; rest &= !(1 << best);
    }
    fn rec(adj: &[u64], order: &[usize], k: usize, w: &Word) -> Option<Word> {
        if k == order.len() { return Some(*w); }
        let v = order[k]; let mut out = None;
        insertions(w, v, adj[v] & w.set, &mut |z| { if let Some(r) = rec(adj, order, k + 1, z) { out = Some(r); true } else { false } });
        out
    }
    rec(adj, &order, 0, &Word::empty())
}

struct H { edges: Vec<(usize, usize)>, cuts: Vec<u64>, first: Vec<(usize, u128)> }

fn all_perms(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![]; let mut a: Vec<usize> = (0..n).collect();
    fn go(a: &mut Vec<usize>, i: usize, out: &mut Vec<Vec<usize>>) { if i == a.len() { out.push(a.clone()); return; }
        for j in i..a.len() { a.swap(i, j); go(a, i + 1, out); a.swap(i, j); } }
    go(&mut a, 0, &mut out); out
}

/// Connected simple graphs on n points up to isomorphism, by adding edges to a spanning tree one at a time.
/// The representative is the smallest edge mask over all relabelings that sort the degrees.
fn graphs(n: usize) -> Vec<H> {
    let mut id = vec![vec![0usize; n]; n]; let mut pairs = vec![];
    for a in 0..n { for b in a + 1..n { id[a][b] = pairs.len(); id[b][a] = pairs.len(); pairs.push((a, b)); } }
    let perms = all_perms(n);
    let deg = |g: u32| { let mut d = vec![0usize; n]; for (i, &(a, b)) in pairs.iter().enumerate() { if g >> i & 1 == 1 { d[a] += 1; d[b] += 1; } } d };
    let map = |g: u32, p: &Vec<usize>| { let mut h = 0u32; let mut m = g; while m != 0 { let i = m.trailing_zeros() as usize; m &= m - 1; let (a, b) = pairs[i]; h |= 1 << id[p[a]][p[b]]; } h };
    let canon = |g: u32| -> u32 { let d = deg(g); let mut best = u32::MAX;
        'p: for p in &perms { let mut q = [0usize; 10]; for a in 0..n { q[p[a]] = d[a]; }
            for i in 1..n { if q[i - 1] < q[i] { continue 'p; } }
            best = best.min(map(g, p)); } best };
    let maxe = if n >= 3 { 3 * n - 6 } else { 1 };
    // trees by adding leaves
    let mut level: HashSet<u32> = HashSet::new(); level.insert(0);
    // start: grow trees on points 0..t, stored with labels of the full point set (unsorted canon is harmless)
    let mut trees: HashSet<u32> = HashSet::new(); trees.insert(1 << id[0][1]);
    for t in 2..n { let mut nx = HashSet::new(); for &g in &trees { for a in 0..t { nx.insert(g | 1 << id[a][t]); } } trees = nx; if trees.len() > 200000 { break; } }
    level.clear(); for g in trees { level.insert(canon(g)); }
    let mut all: Vec<u32> = vec![]; 
    for _e in n - 1..=maxe { let mut v: Vec<u32> = level.iter().copied().collect(); v.sort(); all.extend(&v);
        let mut nx = HashSet::new(); let mut raw = HashSet::new();
        for g in v { for i in 0..pairs.len() { if g >> i & 1 == 0 && raw.insert(g | 1 << i) { nx.insert(canon(g | 1 << i)); } } } level = nx; }
    all.into_iter().map(|g| {
        let edges: Vec<(usize, usize)> = (0..pairs.len()).filter(|i| g >> i & 1 == 1).map(|i| pairs[i]).collect();
        let nc = (1usize << (n - 1)) - 1; let full = (1usize << n) - 1;
        let cuts = (1..=nc).map(|s| edges.iter().enumerate().fold(0u64, |c, (i, &(a, b))| if (s >> a ^ s >> b) & 1 == 1 { c | 1 << i } else { c })).collect();
        let auts: Vec<&Vec<usize>> = perms.iter().filter(|p| map(g, p) == g).collect();
        let mut done = 0u128; let mut first = vec![];
        for s in 1..=nc { if done >> s & 1 == 1 { continue; } first.push((s - 1, done >> 1));
            for p in &auts { let mut t = 0; for a in 0..n { if s >> a & 1 == 1 { t |= 1 << p[a]; } } if t > nc { t = full ^ t; } done |= 1 << t; } }
        H { edges, cuts, first }
    }).collect()
}

struct Search<'a> { h: &'a H, ne: usize, thr: i64, meet: &'a Vec<Vec<u64>>, even: &'a Vec<u64>, nodes: u64, tests: u64, full: u64, hist: Vec<u64>, out: Vec<String> }

impl<'a> Search<'a> {
    fn adjacency(&self, xs: &[usize]) -> Vec<u64> {
        let mut a = vec![0u64; self.ne + xs.len()];
        for (i, &x) in xs.iter().enumerate() { let c = self.h.cuts[x]; a[self.ne + i] = c; for e in 0..self.ne { if c >> e & 1 == 1 { a[e] |= 1 << (self.ne + i); } } }
        a
    }
    fn test(&mut self, xs: &[usize], hint: &Word) -> Option<Word> {
        self.tests += 1; let a = self.adjacency(xs); let v = a.len() - 1;
        let mut comp = 1u64 << v; loop { let mut n = comp; let mut m = comp; while m != 0 { let u = m.trailing_zeros() as usize; m &= m - 1; n |= a[u]; } if n == comp { break; } comp = n; }
        if (comp & !(1 << v)) & !hint.set == 0 {
            let mut w = Word::empty(); for i in 0..hint.len { if comp >> hint.w[i] & 1 == 1 { w.w[w.len] = hint.w[i]; w.len += 1; } } w.set = comp & !(1 << v);
            let mut r = None; if insertions(&w, v, a[v], &mut |z| { r = Some(*z); true }) { return r; }
        }
        self.full += 1; diagram(&a, comp)
    }
    fn rec(&mut self, xs: &mut Vec<usize>, alive: &[u64], hint: &Word, cand: &[usize]) {
        self.nodes += 1; let d = xs.len();
        if d >= self.ne {
            let (mut e, mut t) = (0i64, 0i64); for i in 0..alive.len() { e += (alive[i] & self.even[i]).count_ones() as i64; t += alive[i].count_ones() as i64; }
            let f = 2 * e - t;
            self.hist[f.unsigned_abs() as usize] += 1;
            if f.abs() >= self.thr { let a = self.adjacency(xs);
                if (0..self.ne).all(|p| (0..self.ne).all(|q| p == q || a[p] & !a[q] != 0)) {
                    self.out.push(format!("{} {} {} {:?} ; {:?}", f, self.ne, d, self.h.edges, xs.iter().map(|x| x + 1).collect::<Vec<_>>())); } }
        }
        let mut ok = vec![]; let last = self.h.cuts[xs[d - 1]];
        for &c in cand { let m = self.h.cuts[c]; if m & !last == 0 || last & !m == 0 { continue; }
            xs.push(c); if let Some(w) = self.test(xs, hint) { ok.push((c, w)); } xs.pop(); }
        let list: Vec<usize> = ok.iter().map(|p| p.0).collect();
        for (i, (c, w)) in ok.iter().enumerate() {
            if d + list.len() - i < self.ne { break; }
            let nw: Vec<u64> = alive.iter().zip(&self.meet[*c]).map(|(a, b)| a & b).collect();
            xs.push(*c); self.rec(xs, &nw, w, &list[i + 1..]); xs.pop();
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let r: usize = a[1].parse().unwrap(); let thr: i64 = a[2].parse().unwrap(); let nt: usize = a[3].parse().unwrap();
    let stride: usize = a.get(4).map_or(1, |s| s.parse().unwrap()); let off: usize = a.get(5).map_or(0, |s| s.parse().unwrap());
    let t0 = Instant::now(); let hs = graphs(r + 1);
    let mut tasks: Vec<(usize, usize)> = vec![]; for (i, h) in hs.iter().enumerate() { for k in 0..h.first.len() { tasks.push((i, k)); } }
    let tasks: Vec<_> = tasks.into_iter().skip(off).step_by(stride).collect();
    eprintln!("rank {r}: {} connected graphs with at most {} edges, {} tasks, set-up {:.1}s", hs.len(), 3 * r - 3, tasks.len(), t0.elapsed().as_secs_f64());
    let next = AtomicUsize::new(0); let done = AtomicUsize::new(0); let nodes = AtomicU64::new(0); let tests = AtomicU64::new(0); let full = AtomicU64::new(0);
    let hist = Mutex::new(vec![0u64; 1 << 15]);
    std::thread::scope(|s| { for _ in 0..nt { s.spawn(|| loop {
        let t = next.fetch_add(1, SeqCst); if t >= tasks.len() { break; }
        let (i, k) = tasks[t]; let h = &hs[i]; let ne = h.edges.len(); let (c0, before) = h.first[k];
        let words = if ne < 6 { 1 } else { 1usize << (ne - 6) }; let bits = 1usize << ne;
        let mut even = vec![0u64; words]; for s in 0..bits { if s.count_ones() % 2 == 0 { even[s >> 6] |= 1 << (s & 63); } }
        let meet: Vec<Vec<u64>> = h.cuts.iter().map(|&c| { let mut m = vec![0u64; words]; for s in 0..bits { if s as u64 & c != 0 { m[s >> 6] |= 1 << (s & 63); } } m }).collect();
        let mut z = Search { h, ne, thr, meet: &meet, even: &even, nodes: 0, tests: 0, full: 0, hist: vec![0; 1 << 15], out: vec![] };
        let cand: Vec<usize> = (0..h.cuts.len()).filter(|&c| c != c0 && before >> c & 1 == 0).collect();
        let mut xs = vec![c0]; let w = z.test(&xs, &Word::empty()).unwrap();
        z.rec(&mut xs, &meet[c0], &w, &cand);
        nodes.fetch_add(z.nodes, SeqCst); tests.fetch_add(z.tests, SeqCst); full.fetch_add(z.full, SeqCst);
        let mut g = hist.lock().unwrap(); for (q, v) in z.hist.iter().enumerate() { g[q] += v; }
        for l in &z.out { println!("{l}"); }
        let dn = done.fetch_add(1, SeqCst) + 1;
        if dn % 200 == 0 || dn == tasks.len() || z.nodes > 3_000_000 { eprintln!("{:.0}s {dn}/{} tasks, nodes {}, this task {} edges {} nodes, largest |f| {}", t0.elapsed().as_secs_f64(), tasks.len(), nodes.load(SeqCst), ne, z.nodes, g.iter().rposition(|&v| v > 0).unwrap_or(0)); }
    }); } });
    let g = hist.lock().unwrap();
    println!("# rank {r}: tasks {} nodes {} tests {} full searches {} time {:.1}s", tasks.len(), nodes.load(SeqCst), tests.load(SeqCst), full.load(SeqCst), t0.elapsed().as_secs_f64());
    println!("# distribution of |f| over sets with at least |H| cuts: {:?}", g.iter().enumerate().filter(|p| *p.1 > 0).collect::<Vec<_>>());
}
