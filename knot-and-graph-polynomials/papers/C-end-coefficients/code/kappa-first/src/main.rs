// Used for: Proposition prop:values, ranks 2 to 6 (first program).
// Build and run: cargo build --release --offline; ./target/release/t3c_kappa RANK SMALLEST_F THREADS.
//! Exhaustive computation of kappa(r): the largest |f| over bipartite circle graphs whose biadjacency
//! matrix has rank r over the field with two elements.  Written from scratch by the referee.
//!
//! Method. A bipartite circle graph with classes X, Y is a fundamental graph of a planar graph H
//! (de Fraysseix), so the class Y is the edge set of a simple graph G on r+1 vertices and every x in X
//! is a cut of G (x is adjacent to the edges of G that cross the cut).  The program takes every connected
//! simple graph G on r+1 vertices up to isomorphism and adds cuts one at a time.
//! It uses: |X| <= |Y| (exchange the classes), no neighbourhood inside another one in X (Lemma 2.2(3)),
//! and that induced subgraphs of circle graphs are circle graphs.
//! Circle test: "yes" by inserting a chord in a stored chord word, or by Naji's linear system
//! (Geelen-Lee, arXiv 1807.10988, Theorem 1.1); "no" only by Naji's system.
//!
//! Usage: t3c_kappa r THRESHOLD THREADS [MAXGRAPHS]
//! Prints every reduced graph with |f| >= THRESHOLD as "G f |X| |Y| edges ; cuts".
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::*};
use std::sync::Mutex;
use std::time::Instant;

/// Naji's system for a graph with adjacency masks adj.
fn naji(adj: &[u32]) -> bool {
    let n = adj.len();
    let id = |u: usize, v: usize| u * n + v;
    let mut par: Vec<u16> = (0..(n * n) as u16).collect();
    let mut pr: Vec<u8> = vec![0; n * n];
    fn find(par: &mut [u16], pr: &mut [u8], a: usize) -> (usize, u8) {
        let mut r = a; let mut p = 0u8;
        while par[r] as usize != r { p ^= pr[r]; r = par[r] as usize; }
        let (mut c, mut q) = (a, p);
        while par[c] as usize != c {
            let nx = par[c] as usize; let o = pr[c];
            par[c] = r as u16; pr[c] = q; q ^= o; c = nx;
        }
        (r, p)
    }
    let mut join = |par: &mut [u16], pr: &mut [u8], a: usize, b: usize, c: u8| -> bool {
        let (ra, pa) = find(par, pr, a); let (rb, pb) = find(par, pr, b);
        if ra == rb { return pa ^ pb == c; }
        par[ra] = rb as u16; pr[ra] = pa ^ pb ^ c; true
    };
    for v in 0..n { for w in v + 1..n { if adj[v] >> w & 1 == 1 {
        if !join(&mut par, &mut pr, id(v, w), id(w, v), 1) { return false; }
        for x in 0..n { if x != v && x != w && adj[x] >> v & 1 == 0 && adj[x] >> w & 1 == 0 {
            if !join(&mut par, &mut pr, id(x, v), id(x, w), 0) { return false; }
        }}
    }}}
    // the remaining equations, over the classes
    let mut num = vec![u16::MAX; n * n]; let mut cnt = 0usize;
    const W: usize = 10;
    let mut basis: Vec<Option<[u64; W]>> = vec![None; W * 64];
    for v in 0..n { for w in v + 1..n { if adj[v] >> w & 1 == 0 {
        let mut c = adj[v] & adj[w];
        while c != 0 {
            let x = c.trailing_zeros() as usize; c &= c - 1;
            let mut row = [0u64; W]; let mut rhs = 1u8;
            for e in [id(v, w), id(w, v), id(x, v), id(x, w)] {
                let (r, p) = find(&mut par, &mut pr, e); rhs ^= p;
                if num[r] == u16::MAX { num[r] = cnt as u16; cnt += 1; assert!(cnt < W * 64 - 1); }
                let k = num[r] as usize; row[k >> 6] ^= 1 << (k & 63);
            }
            if rhs == 1 { row[W - 1] ^= 1 << 63; }
            loop {
                let mut piv = usize::MAX;
                for i in 0..W { if row[i] != 0 { piv = i * 64 + row[i].trailing_zeros() as usize; break; } }
                if piv == usize::MAX { break; }
                if piv == W * 64 - 1 { return false; }
                match &basis[piv] {
                    Some(b) => for i in 0..W { row[i] ^= b[i]; },
                    None => { basis[piv] = Some(row); break; }
                }
            }
        }
    }}}
    true
}

/// All ways to insert chord v with neighbour mask target; the first one is returned.
fn insert(word: &[u8], v: u8, target: u32) -> Option<Vec<u8>> {
    let l = word.len();
    let mut p = [0u32; 65];
    for i in 0..l { p[i + 1] = p[i] ^ (1 << word[i]); }
    for i in 0..=l { for j in i..=l { if p[i] ^ p[j] == target {
        let mut w = Vec::with_capacity(l + 2);
        w.extend_from_slice(&word[..i]); w.push(v); w.extend_from_slice(&word[i..j]); w.push(v);
        w.extend_from_slice(&word[j..]); return Some(w);
    }}}
    None
}
/// Search for a chord word with a limit on the number of steps.
fn find_word(adj: &[u32], limit: usize) -> Option<Vec<u8>> {
    let n = adj.len(); let mut order = vec![]; let mut seen = 0u32;
    for s in 0..n { if seen >> s & 1 == 0 {
        seen |= 1 << s; let mut q = vec![s]; let mut h = 0;
        while h < q.len() { let v = q[h]; h += 1; order.push(v);
            for w in 0..n { if adj[v] >> w & 1 == 1 && seen >> w & 1 == 0 { seen |= 1 << w; q.push(w); } } }
    }}
    fn rec(adj: &[u32], order: &[usize], k: usize, word: &[u8], placed: u32, steps: &mut usize) -> Option<Vec<u8>> {
        if k == order.len() { return Some(word.to_vec()); }
        if *steps == 0 { return None; } *steps -= 1;
        let v = order[k]; let t = adj[v] & placed; let l = word.len();
        let mut p = [0u32; 65];
        for i in 0..l { p[i + 1] = p[i] ^ (1 << word[i]); }
        for i in 0..=l { for j in i..=l { if p[i] ^ p[j] == t {
            let mut w = Vec::with_capacity(l + 2);
            w.extend_from_slice(&word[..i]); w.push(v as u8); w.extend_from_slice(&word[i..j]); w.push(v as u8);
            w.extend_from_slice(&word[j..]);
            if let Some(z) = rec(adj, order, k + 1, &w, placed | 1 << v, steps) { return Some(z); }
        }}}
        None
    }
    let mut s = limit; rec(adj, &order, 0, &[], 0, &mut s)
}

struct G { edges: Vec<(usize, usize)>, cuts: Vec<u32>, orbit_first: Vec<(usize, u64)> }

fn graphs(nv: usize) -> Vec<G> {
    let mut pairs = vec![]; for a in 0..nv { for b in a + 1..nv { pairs.push((a, b)); } }
    let m = pairs.len();
    let mut perms: Vec<Vec<usize>> = vec![vec![]];
    for i in 0..nv { let mut n = vec![]; for p in &perms { for k in 0..=i { let mut q = p.clone(); q.insert(k, i); n.push(q); } } perms = n; }
    let idx = |a: usize, b: usize| pairs.iter().position(|&p| p == (a.min(b), a.max(b))).unwrap();
    let ep: Vec<Vec<usize>> = perms.iter().map(|p| pairs.iter().map(|&(a, b)| idx(p[a], p[b])).collect()).collect();
    let mut seen = vec![false; 1 << m]; let mut out = vec![];
    for g in 0usize..1 << m {
        if seen[g] { continue; }
        let mut auts = vec![];
        for (k, e) in ep.iter().enumerate() {
            let mut h = 0usize; for i in 0..m { if g >> i & 1 == 1 { h |= 1 << e[i]; } }
            seen[h] = true; if h == g { auts.push(k); }
        }
        if nv >= 3 && g.count_ones() as usize > 3 * nv - 6 { continue; }
        let mut comp = 1u32; loop { let o = comp;
            for i in 0..m { if g >> i & 1 == 1 { let (a, b) = pairs[i]; if comp >> a & 1 != comp >> b & 1 { comp |= 1 << a | 1 << b; } } }
            if comp == o { break; } }
        if comp != (1 << nv) - 1 { continue; }
        let edges: Vec<_> = (0..m).filter(|i| g >> i & 1 == 1).map(|i| pairs[i]).collect();
        let nc = (1usize << (nv - 1)) - 1; let full = (1usize << nv) - 1;
        let cutmask = |s: usize| { let mut c = 0u32; for (i, &(a, b)) in edges.iter().enumerate() { if s >> a & 1 != s >> b & 1 { c |= 1 << i; } } c };
        // cut s (1..=nc) is the vertex set s, which avoids the last vertex
        let mut orb = vec![usize::MAX; nc + 1]; let mut of = vec![]; let mut before = 0u64;
        for s in 1..=nc { if orb[s] != usize::MAX { continue; }
            let mut mem = 0u64;
            for &k in &auts { let p = &perms[k]; let mut t = 0usize; for a in 0..nv { if s >> a & 1 == 1 { t |= 1 << p[a]; } }
                if t > nc { t = full ^ t; } orb[t] = s; mem |= 1 << (t - 1); }
            of.push((s - 1, before)); before |= mem;
        }
        out.push(G { cuts: (1..=nc).map(cutmask).collect(), edges, orbit_first: of });
    }
    out
}

struct Ctx<'a> { g: &'a G, gi: usize, ny: usize, thr: i32, nodes: u64, tests: u64, hist: Vec<u64>, found: Vec<String>, stack: Vec<Vec<i32>> }

impl<'a> Ctx<'a> {
    fn adj(&self, xs: &[usize]) -> Vec<u32> {
        let ny = self.ny; let mut a = vec![0u32; ny + xs.len()];
        for (i, &x) in xs.iter().enumerate() { let c = self.g.cuts[x]; a[ny + i] = c;
            for y in 0..ny { if c >> y & 1 == 1 { a[y] |= 1 << (ny + i); } } }
        a
    }
    fn test(&mut self, xs: &[usize], word: &Option<Vec<u8>>) -> Option<Option<Vec<u8>>> {
        self.tests += 1;
        let k = xs.len() - 1; let c = self.g.cuts[xs[k]];
        if let Some(w) = word { if let Some(z) = insert(w, (self.ny + k) as u8, c) { return Some(Some(z)); } }
        let a = self.adj(xs);
        if !naji(&a) { return None; }
        Some(find_word(&a, 300))
    }
    /// cand: cuts that may still be added (each keeps the circle property with xs, as far as known)
    fn rec(&mut self, xs: &mut Vec<usize>, word: Option<Vec<u8>>, cand: &[usize]) {
        self.nodes += 1; let d = xs.len();
        let f = *self.stack[d].last().unwrap(); // coefficient of the full cover
        let af = f.unsigned_abs() as usize; self.hist[af] += 1;
        if af as i32 >= self.thr {
            let a = self.adj(xs); let ny = self.ny;
            let red = (0..ny).all(|p| (0..ny).all(|q| p == q || a[p] & !a[q] != 0));
            if red { let w = find_word(&a, 2_000_000);
                self.found.push(format!("{} {} {} {} {:?} ; {:?} ; {}", self.gi, f, d, ny, self.g.edges,
                    xs.iter().map(|&x| x + 1).collect::<Vec<_>>(),
                    w.map_or("NO_WORD".into(), |w| w.iter().map(|&c| (b'A' + c) as char).collect::<String>()))); }
        }
        if d == self.ny { return; }
        // which candidates really extend xs
        let mut ok: Vec<(usize, Option<Vec<u8>>)> = vec![];
        for &c in cand { let cc = self.g.cuts[c];
            if xs.last().map_or(false, |&l| { let m = self.g.cuts[l]; m & !cc == 0 || cc & !m == 0 }) { continue; }
            xs.push(c); if let Some(w) = self.test(xs, &word) { ok.push((c, w)); } xs.pop();
        }
        let list: Vec<usize> = ok.iter().map(|p| p.0).collect();
        for (i, (c, w)) in ok.into_iter().enumerate() {
            let cc = self.g.cuts[c] as usize;
            let (lo, hi) = self.stack.split_at_mut(d + 1);
            hi[0].copy_from_slice(&lo[d]);
            for z in 0..lo[d].len() { hi[0][z | cc] -= lo[d][z]; }
            xs.push(c); self.rec(xs, w, &list[i + 1..]); xs.pop();
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let r: usize = a[1].parse().unwrap(); let thr: i32 = a[2].parse().unwrap(); let nt: usize = a[3].parse().unwrap();
    let gs = graphs(r + 1);
    let t0 = Instant::now();
    // tasks: graph, orbit representative that X contains (no member of an earlier orbit is used)
    let mut tasks = vec![];
    for (i, g) in gs.iter().enumerate() { for k in 0..g.orbit_first.len() { tasks.push((i, k)); } }
    tasks.sort_by_key(|&(i, k)| (std::cmp::Reverse(gs[i].edges.len()), i, k));
    if let Some(m) = a.get(4) { tasks.truncate(m.parse().unwrap()); }
    eprintln!("rank {r}: {} connected graphs, {} tasks", gs.len(), tasks.len());
    let next = AtomicUsize::new(0); let nodes = AtomicU64::new(0); let tests = AtomicU64::new(0);
    let hist = Mutex::new(vec![0u64; 1 << 14]);
    std::thread::scope(|s| { for _ in 0..nt { s.spawn(|| loop {
        let t = next.fetch_add(1, SeqCst); if t >= tasks.len() { break; }
        let (i, k) = tasks[t]; let g = &gs[i]; let ny = g.edges.len(); let (first, before) = g.orbit_first[k];
        let mut c = Ctx { g, gi: i, ny, thr, nodes: 0, tests: 0, hist: vec![0; 1 << 14], found: vec![], stack: vec![vec![0; 1 << ny]; ny + 1] };
        c.stack[0][0] = 1; c.stack[1][0] = 1; c.stack[1][g.cuts[first] as usize] -= 1;
        let cand: Vec<usize> = (0..g.cuts.len()).filter(|&x| x != first && before >> x & 1 == 0).collect();
        let mut xs = vec![first]; let w = find_word(&c.adj(&xs), 300);
        c.rec(&mut xs, w, &cand);
        nodes.fetch_add(c.nodes, SeqCst); tests.fetch_add(c.tests, SeqCst);
        let mut h = hist.lock().unwrap(); for (z, v) in c.hist.iter().enumerate() { h[z] += v; }
        for l in &c.found { println!("{l}"); }
        eprintln!("{:.0}s task {t}/{} graph {i} edges {ny} nodes {} tests {} | largest |f| so far {}", t0.elapsed().as_secs_f64(), tasks.len(), c.nodes, c.tests,
            h.iter().rposition(|&v| v > 0).unwrap_or(0));
    }); } });
    let h = hist.lock().unwrap();
    println!("# rank {r}: nodes {} circle tests {} time {:.1}s", nodes.load(SeqCst), tests.load(SeqCst), t0.elapsed().as_secs_f64());
    println!("# distribution of |f|: {:?}", h.iter().enumerate().filter(|p| *p.1 > 0).collect::<Vec<_>>());
}
