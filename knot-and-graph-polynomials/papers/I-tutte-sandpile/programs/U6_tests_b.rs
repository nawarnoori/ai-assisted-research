// Tests of U4 in the second independent check. Written from scratch; no crates.
// N[c,m] is computed by a transfer over set partitions of the active vertices.
use std::collections::HashMap;
type I = i128;
#[derive(Clone)]
struct G { n: usize, e: Vec<(usize, usize, I)> }
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn below(&mut self, k: usize) -> usize { (self.next() % k as u64) as usize }
}
fn comps(g: &G) -> (usize, Vec<usize>) {
    let mut l: Vec<usize> = (0..g.n).collect();
    for &(a, b, _) in &g.e { let (x, y) = (l[a], l[b]); if x != y { for z in l.iter_mut() { if *z == y { *z = x } } } }
    let mut s = l.clone(); s.sort(); s.dedup(); (s.len(), l)
}
const K: usize = 4;
// N[c][m] for c,m <= K; None on overflow
fn tutte(g: &G) -> Option<[[I; K + 1]; K + 1]> {
    let (cg, _) = comps(g);
    let w = K + cg + 1;
    let mut last = vec![usize::MAX; g.n];
    for (i, &(a, b, _)) in g.e.iter().enumerate() { last[a] = i; last[b] = i; }
    let iso = last.iter().filter(|&&x| x == usize::MAX).count();
    let mut act: Vec<usize> = vec![];
    let mut st: HashMap<Vec<u8>, Vec<I>> = HashMap::new();
    let mut p0 = vec![0; w * (K + 1)];
    if iso < w { p0[iso * (K + 1)] = 1; }
    st.insert(vec![], p0);
    fn canon(k: &mut Vec<u8>) { let mut m = [255u8; 64]; let mut c = 0; for x in k.iter_mut() { if m[*x as usize] == 255 { m[*x as usize] = c; c += 1; } *x = m[*x as usize]; } }
    for (i, &(a, b, wt)) in g.e.iter().enumerate() {
        for v in [a, b] { if !act.contains(&v) { act.push(v);
            let mut ns = HashMap::new();
            for (mut k, p) in st { let nw = k.iter().max().map_or(0, |x| x + 1); k.push(nw); ns.insert(k, p); }
            st = ns; } }
        let ia = act.iter().position(|&v| v == a).unwrap();
        let ib = act.iter().position(|&v| v == b).unwrap();
        let mut drop: Vec<usize> = vec![];
        if last[a] == i { drop.push(ia) }
        if last[b] == i && ib != ia { drop.push(ib) }
        drop.sort(); drop.reverse();
        let mut ns: HashMap<Vec<u8>, Vec<I>> = HashMap::new();
        for (k, p) in st {
            for take in 0..2 {
                let mut k2 = k.clone(); let mut p2 = p.clone();
                if take == 1 {
                    if wt == 0 { continue; }
                    if k[ia] == k[ib] { // one more cycle
                        for c in 0..w { for m in (0..=K).rev() { p2[c * (K + 1) + m] = if m > 0 { p[c * (K + 1) + m - 1].checked_mul(wt)? } else { 0 }; } }
                    } else { let (x, y) = (k[ia], k[ib]); for z in k2.iter_mut() { if *z == y { *z = x } } for z in p2.iter_mut() { *z = z.checked_mul(wt)?; } }
                }
                for &d in &drop {
                    let l = k2[d]; k2.remove(d);
                    if !k2.contains(&l) { // component closed
                        for c in (0..w).rev() { for m in 0..=K { p2[c * (K + 1) + m] = if c > 0 { p2[(c - 1) * (K + 1) + m] } else { 0 }; } }
                    }
                }
                canon(&mut k2);
                let t = ns.entry(k2).or_insert_with(|| vec![0; w * (K + 1)]);
                for j in 0..p2.len() { t[j] = t[j].checked_add(p2[j])?; }
            }
        }
        st = ns;
        for &d in &drop { act.remove(d); }
    }
    let p = &st[&vec![]];
    let mut r = [[0; K + 1]; K + 1];
    for c in 0..=K { for m in 0..=K { r[c][m] = p[(c + cg) * (K + 1) + m]; } }
    Some(r)
}
fn red_lap(g: &G) -> Vec<Vec<I>> {
    let (_, l) = comps(g);
    // roots: the vertex whose index equals the smallest index in its component
    let mut keep = vec![]; let mut seen = vec![];
    for v in 0..g.n { if seen.contains(&l[v]) { keep.push(v) } else { seen.push(l[v]) } }
    let mut f = vec![vec![0; g.n]; g.n];
    for &(a, b, w) in &g.e { if a != b { f[a][a] += w; f[b][b] += w; f[a][b] -= w; f[b][a] -= w; } }
    keep.iter().map(|&a| keep.iter().map(|&b| f[a][b]).collect()).collect()
}
fn smith(mut a: Vec<Vec<I>>) -> Option<Vec<I>> {
    let n = a.len(); let mut d = vec![];
    for s in 0..n {
        loop {
            let mut best = (0, s, s);
            for i in s..n { for j in s..n { let v = a[i][j].abs(); if v != 0 && (best.0 == 0 || v < best.0) { best = (v, i, j) } } }
            if best.0 == 0 { while d.len() < n { d.push(0) } return Some(d); }
            a.swap(s, best.1); for r in a.iter_mut() { r.swap(s, best.2) }
            let pv = a[s][s]; let mut clean = true;
            for i in s + 1..n { let q = a[i][s].div_euclid(pv); if q != 0 { for j in s..n { let x = q.checked_mul(a[s][j])?; a[i][j] = a[i][j].checked_sub(x)?; } } if a[i][s] != 0 { clean = false } }
            for j in s + 1..n { let q = a[s][j].div_euclid(pv); if q != 0 { for i in s..n { let x = q.checked_mul(a[i][s])?; a[i][j] = a[i][j].checked_sub(x)?; } } if a[s][j] != 0 { clean = false } }
            if !clean { continue; }
            let mut bad = None;
            'o: for i in s + 1..n { for j in s + 1..n { if a[i][j] % pv != 0 { bad = Some(i); break 'o; } } }
            if let Some(i) = bad { for j in s..n { let x = a[i][j]; a[s][j] = a[s][j].checked_add(x)?; } continue; }
            d.push(pv.abs()); break;
        }
    }
    Some(d)
}
fn fitt(h: &Vec<I>, k: usize) -> Option<I> { if k >= h.len() { return Some(1) } let mut p: I = 1; for x in &h[..h.len() - k] { p = p.checked_mul(*x)?; } Some(p) }
fn within(n: I, f: I) -> bool { if f == 0 { n == 0 } else { n % f == 0 } }
fn corank(g: &G, p: I) -> usize {
    let mut a = red_lap(g); let n = a.len(); let mut rk = 0;
    for r in a.iter_mut() { for x in r.iter_mut() { *x = x.rem_euclid(p) } }
    for c in 0..n { if let Some(i) = (rk..n).find(|&i| a[i][c] != 0) { a.swap(i, rk);
        let inv = (1..p).find(|z| z * a[rk][c] % p == 1).unwrap();
        for i in rk + 1..n { if a[i][c] != 0 { let q = a[i][c] * inv % p; for j in c..n { a[i][j] = (a[i][j] - q * a[rk][j]).rem_euclid(p); } } }
        rk += 1; } }
    n - rk
}
// --- small simple graphs as adjacency masks
fn nonplanar(adj: &Vec<u32>) -> bool { // connected simple graph, Wagner: contract down
    let n = adj.len();
    if n < 5 { return false; }
    if n == 5 && adj.iter().all(|a| a.count_ones() == 4) { return true; }
    if n == 5 { return false; }
    let e: u32 = adj.iter().map(|a| a.count_ones()).sum::<u32>() / 2;
    if e < 9 { return false; }
    if n == 6 { for s in 0u32..64 { if s.count_ones() == 3 { let t = 63 ^ s; if (0..6).all(|v| if s >> v & 1 == 1 { adj[v] & t == t } else { adj[v] & s == s }) { return true; } } } }
    for a in 0..n { for b in a + 1..n { if adj[a] >> b & 1 == 1 { if nonplanar(&contract(adj, a, b)) { return true; } } } }
    false
}
fn contract(adj: &Vec<u32>, a: usize, b: usize) -> Vec<u32> {
    let f = |m: u32| { let m = if m >> b & 1 == 1 { m | 1 << a } else { m }; (m & ((1 << b) - 1)) | (m >> (b + 1) << b) };
    let mut r = vec![];
    for v in 0..adj.len() { if v == b { continue; } let mut m = adj[v]; if v == a { m |= adj[b]; m &= !(1 << a); m &= !(1 << b); r.push((m & ((1 << b) - 1)) | (m >> (b + 1) << b)); } else { r.push(f(m)); } }
    r
}
fn classes(n: usize) -> Vec<Vec<(usize, usize)>> { // all simple graphs up to isomorphism
    let mut pr = vec![]; for a in 0..n { for b in a + 1..n { pr.push((a, b)) } }
    let mut perms: Vec<Vec<usize>> = vec![vec![]];
    for _ in 0..n { let mut q = vec![]; for p in perms { for v in 0..n { if !p.contains(&v) { let mut r = p.clone(); r.push(v); q.push(r) } } } perms = q; }
    let maps: Vec<Vec<u8>> = perms.iter().map(|p| pr.iter().map(|&(a, b)| { let (x, y) = (p[a].min(p[b]), p[a].max(p[b])); pr.iter().position(|&z| z == (x, y)).unwrap() as u8 }).collect()).collect();
    let mut seen = vec![0u64; ((1usize << pr.len()) + 63) / 64];
    let mut out = vec![];
    for m in 0..1usize << pr.len() { if seen[m / 64] >> (m % 64) & 1 == 1 { continue; }
        let bits: Vec<usize> = (0..pr.len()).filter(|i| m >> i & 1 == 1).collect();
        for mp in &maps { let mut k = 0usize; for &b in &bits { k |= 1 << mp[b] } seen[k / 64] |= 1 << (k % 64); }
        out.push(bits.iter().map(|&b| pr[b]).collect()); }
    out
}
fn adj_of(n: usize, e: &Vec<(usize, usize)>) -> Vec<u32> { let mut a = vec![0; n]; for &(x, y) in e { a[x] |= 1 << y; a[y] |= 1 << x } a }
fn connected(n: usize, e: &Vec<(usize, usize)>) -> bool { comps(&G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() }).0 == 1 }
#[derive(Default)]
struct Stat { tested: usize, skipped: usize, f: [usize; 4], fail: HashMap<(usize, usize), usize>, first: Option<String>, cor: usize, disc: usize, inf: usize }
fn check(g: &G, s: &mut Stat, unit: bool) {
    let r = (|| { let h = smith(red_lap(g))?; let t = tutte(g)?; Some((h, t)) })();
    let (h, t) = match r { Some(x) => x, None => { s.skipped += 1; return; } };
    s.tested += 1;
    if comps(g).0 > 1 { s.disc += 1 } if h.last() == Some(&0) { s.inf += 1 }
    for k in 0..=K { let f = match fitt(&h, 2 * k) { Some(f) => f, None => { s.skipped += 1; continue; } };
        if k > 0 && k < 4 && f != 1 { s.f[k] += 1 }
        for c in 0..=k { let m = k - c; if !within(t[c][m], f) { *s.fail.entry((c, m)).or_insert(0) += 1; if s.first.is_none() { s.first = Some(format!("n={} e={:?} h={:?} N[{},{}]={}", g.n, g.e, h, c, m, t[c][m])) } } }
        if unit { // coefficient of X^k in sum N (-X)^c (X/(1-X))^m
            let mut cj: I = 0; for c in 0..=k { for m in 0..=k - c { let j = k - c - m; let mut b: I = 1; if m == 0 { if j > 0 { b = 0 } } else { for i in 0..j { b = b * (m + i) as I / (i + 1) as I } } cj += if c % 2 == 0 { b * t[c][m] } else { -b * t[c][m] }; } }
            if !within(cj, f) { s.cor += 1 } }
    }
}
fn show(name: &str, s: &Stat) { println!("{name}: tested {} skipped(overflow) {} | Fitt_2,4,6 != Z: {} {} {} | disconnected {} infinite K {} | failures {:?} | Corollary-2 failures {}", s.tested, s.skipped, s.f[1], s.f[2], s.f[3], s.disc, s.inf, s.fail, s.cor); if let Some(f) = &s.first { println!("   first failure: {f}") } }
fn triangulation(n: usize, r: &mut Rng) -> Vec<(usize, usize)> {
    let mut f = vec![[0, 1, 2], [0, 1, 2]];
    for v in 3..n { let i = r.below(f.len()); let [a, b, c] = f[i]; f[i] = [a, b, v]; f.push([b, c, v]); f.push([a, c, v]); }
    let edges = |f: &Vec<[usize; 3]>| { let mut e = vec![]; for t in f { for (a, b) in [(t[0], t[1]), (t[1], t[2]), (t[0], t[2])] { let p = (a.min(b), a.max(b)); if !e.contains(&p) { e.push(p) } } } e };
    if n > 4 { for _ in 0..4 * n { let e = edges(&f); let (a, b) = e[r.below(e.len())];
        let ix: Vec<usize> = (0..f.len()).filter(|&i| f[i].contains(&a) && f[i].contains(&b)).collect();
        if ix.len() != 2 { continue; }
        let o = |t: [usize; 3]| *t.iter().find(|&&x| x != a && x != b).unwrap();
        let (c, d) = (o(f[ix[0]]), o(f[ix[1]]));
        if c == d || e.contains(&(c.min(d), c.max(d))) { continue; }
        f[ix[0]] = [c, d, a]; f[ix[1]] = [c, d, b]; } }
    edges(&f)
}
// weights that make the corank modulo p large, by random search with single changes
fn anneal(g: &mut G, p: I, target: usize, zero: bool, steps: usize, r: &mut Rng) -> usize {
    let lo = if zero { 0 } else { 1 };
    for e in g.e.iter_mut() { e.2 = lo + r.below((p - lo) as usize) as I }
    let mut c = corank(g, p);
    for _ in 0..steps { if c >= target { break; } let i = r.below(g.e.len()); let old = g.e[i].2; g.e[i].2 = lo + r.below((p - lo) as usize) as I; let d = corank(g, p); if d >= c || r.below(12) == 0 { c = d } else { g.e[i].2 = old } }
    c
}
fn decorate(g: &mut G, r: &mut Rng) { // loops, pendant edges (bridges), further parallel edges, separate parts, all keep planarity
    for _ in 0..r.below(3) { let v = r.below(g.n); g.e.push((v, v, r.below(13) as I - 6)); }
    for _ in 0..r.below(2) { let v = r.below(g.n); g.e.push((v, g.n, [2, 3, 4, 5, 6, 0, -3][r.below(7)])); g.n += 1; }
    for _ in 0..r.below(3) { let i = r.below(g.e.len()); let (a, b, _) = g.e[i]; g.e.push((a, b, r.below(19) as I - 9)); }
    if r.below(4) == 0 { let v = g.n; let k = [2, 3, 4, 5][r.below(4)]; g.e.push((v, v + 1, k)); g.e.push((v + 1, v + 2, -k)); g.e.push((v, v + 2, 2 * k)); g.n += 3; }
}
fn sort_edges(g: &mut G) { g.e.sort_by_key(|&(a, b, _)| (a.max(b), a.min(b))) }
fn expand(g: &G, p: I, r: &mut Rng) -> G { // weights in 1..p-1 as parallel classes (w edges) or paths (1/w edges), weight 0 as p parallel edges or a path is impossible
    let mut o = G { n: g.n, e: vec![] };
    for &(a, b, w) in &g.e { let w = w.rem_euclid(p); let inv = if w == 0 { 0 } else { (1..p).find(|z| z * w % p == 1).unwrap() };
        if w != 0 && a != b && inv < w || (w != 0 && r.below(4) == 0) { let mut x = a; for i in 0..inv { let y = if i == inv - 1 { b } else { o.n += 1; o.n - 1 }; o.e.push((x, y, 1)); x = y; } }
        else { for _ in 0..if w == 0 { p } else { w } { o.e.push((a, b, 1)) } } }
    o
}
fn minor(adj: &Vec<u32>, n: usize) -> Option<(Vec<usize>, bool)> { // branch-set labels of a K5 (true) or K33 (false) on all vertices
    fn rec(adj: &Vec<u32>, lab: Vec<usize>) -> Option<(Vec<usize>, bool)> {
        let n = adj.len();
        if n == 5 { return if adj.iter().all(|a| a.count_ones() == 4) { Some((lab, true)) } else { None }; }
        if n == 6 { for s in 0u32..64 { if s & 1 == 1 && s.count_ones() == 3 { let t = 63 ^ s; if (0..6).all(|v| if s >> v & 1 == 1 { adj[v] & t == t } else { true }) {
            // relabel: side s gets 0,1,2 and side t gets 3,4,5
            let mut nl = vec![0; 6]; let (mut x, mut y) = (0, 3); for v in 0..6 { if s >> v & 1 == 1 { nl[v] = x; x += 1 } else { nl[v] = y; y += 1 } }
            return Some((lab.iter().map(|&l| nl[l]).collect(), false)); } } } }
        for a in 0..n { for b in a + 1..n { if adj[a] >> b & 1 == 1 { let c = contract(adj, a, b); if !nonplanar(&c) { continue; }
            let l = lab.iter().map(|&l| if l == b { a } else if l > b { l - 1 } else { l }).collect();
            if let Some(x) = rec(&c, l) { return Some(x) } } } }
        None }
    rec(adj, (0..n).collect())
}
fn recipe(n: usize, e: &Vec<(usize, usize)>, r: &mut Rng) -> (G, bool) { // the graph G' of Theorem 5; e may have loops and multiple edges
    let simple: Vec<(usize, usize)> = e.iter().cloned().filter(|x| x.0 != x.1).collect();
    let (lab, k5) = minor(&adj_of(n, &simple), n).unwrap();
    let y = [[1i32, 1, -2], [2, 2, 1], [2, 2, 1]];
    let mut g = G { n, e: vec![] }; let mut used = vec![]; let mut l: Vec<usize> = (0..n).collect();
    let mut order: Vec<usize> = (0..e.len()).collect(); for i in (1..order.len()).rev() { let j = r.below(i + 1); order.swap(i, j) }
    let mut mult = vec![5i32; e.len()];
    for &i in &order { let (a, b) = e[i]; let (p, q) = (lab[a].min(lab[b]), lab[a].max(lab[b]));
        if p == q { if l[a] != l[b] { let (x, z) = (l[a], l[b]); for t in l.iter_mut() { if *t == z { *t = x } } mult[i] = -5; } }
        else if (k5 || (p < 3 && q >= 3)) && !used.contains(&(p, q)) { used.push((p, q)); mult[i] = if k5 { 1 } else { y[p][q - 3] } } }
    for i in 0..e.len() { let (a, b) = e[i]; if mult[i] > 0 { for _ in 0..mult[i] { g.e.push((a, b, 1)) } } else { let k = -mult[i]; let mut x = a; for j in 0..k { let z = if j == k - 1 { b } else { g.n += 1; g.n - 1 }; g.e.push((x, z, 1)); x = z; } } }
    (g, k5)
}
fn cj(t: &[[I; K + 1]; K + 1], k: usize) -> I { let mut cj: I = 0; for c in 0..=k { for m in 0..=k - c { let j = k - c - m; let mut b: I = 1; if m == 0 { if j > 0 { b = 0 } } else { for i in 0..j { b = b * (m + i) as I / (i + 1) as I } } cj += if c % 2 == 0 { b * t[c][m] } else { -b * t[c][m] }; } } cj }
fn vp(mut x: I, p: I) -> usize { if x == 0 { return 99 } let mut v = 0; while x % p == 0 { x /= p; v += 1 } v }
// F(G,w) modulo x^4 for a connected graph; the weights are power series
const J: usize = 4;
fn fser(n: usize, e: &Vec<(usize, usize, [I; J])>) -> Option<[I; J]> {
    let mul = |a: &[I; J], b: &[I; J]| -> Option<[I; J]> { let mut r = [0; J]; for i in 0..J { for j in 0..J - i { r[i + j] = a[i].checked_mul(b[j])?.checked_add(r[i + j])? } } Some(r) };
    let mut last = vec![0; n]; for (i, x) in e.iter().enumerate() { last[x.0] = i; last[x.1] = i }
    let mut act: Vec<usize> = vec![]; let mut st: HashMap<Vec<u8>, Vec<[I; J]>> = HashMap::new(); let mut z = vec![[0; J]; J + 1]; z[0][0] = 1; st.insert(vec![], z);
    for (i, &(a, b, wt)) in e.iter().enumerate() {
        for v in [a, b] { if !act.contains(&v) { act.push(v); st = st.into_iter().map(|(mut k, p)| { let nw = k.iter().max().map_or(0, |x| x + 1); k.push(nw); (k, p) }).collect(); } }
        let (ia, ib) = (act.iter().position(|&v| v == a).unwrap(), act.iter().position(|&v| v == b).unwrap());
        let mut drop = vec![]; if last[a] == i { drop.push(ia) } if last[b] == i && ia != ib { drop.push(ib) } drop.sort(); drop.reverse();
        let mut ns: HashMap<Vec<u8>, Vec<[I; J]>> = HashMap::new();
        for (k, p) in st { for take in 0..2 { let mut k2 = k.clone(); let mut p2 = p.clone();
            if take == 1 { let same = k[ia] == k[ib]; let f = if same { let mut g = [0; J]; for j in 1..J { g[j] = wt[j - 1] } g } else { wt }; for q in p2.iter_mut() { *q = mul(q, &f)? } if !same { let (x, y) = (k[ia], k[ib]); for t in k2.iter_mut() { if *t == y { *t = x } } } }
            for &d in &drop { let l = k2.remove(d); if !k2.contains(&l) { p2.pop(); p2.insert(0, [0; J]); } }
            let mut m = HashMap::new(); for t in k2.iter_mut() { let c = m.len() as u8; *t = *m.entry(*t).or_insert(c) }
            let t = ns.entry(k2).or_insert_with(|| vec![[0; J]; J + 1]); for c in 0..=J { for j in 0..J { t[c][j] = t[c][j].checked_add(p2[c][j])? } } } }
        st = ns; for &d in &drop { act.remove(d); } }
    let p = &st[&vec![]]; let mut r = [0; J]; let mut f = [0; J]; f[0] = 1; // f = (x/t)^c, x/t = -(x + x^2 + ...)
    for c in 1..=J { let q = mul(&p[c], &f)?; for j in 0..J { r[j] += q[j] } f = mul(&f, &[0, -1, -1, -1])?; }
    Some(r)
}
fn main() {
    let arg: Vec<String> = std::env::args().collect(); let mode = arg[1].as_str(); let num: usize = arg.get(2).map_or(0, |x| x.parse().unwrap()); let seed: u64 = arg.get(3).map_or(88172645463325252, |x| x.parse::<u64>().unwrap() * 7919 + 12345);
    let mut r = Rng(seed); for _ in 0..20 { r.next(); }
    match mode {
        "small" => { // every connected simple graph with at most num vertices, weights 1; then random weights on the planar ones; Theorem 3 on all
            let mut tot = 0;
            for n in 1..=num { let (mut pl, mut npl) = (0, 0); let mut s = Stat::default(); let mut w = Stat::default(); let mut u = Stat::default(); let mut nw = Stat::default();
                for e in classes(n) { if !connected(n, &e) { continue; } let np = nonplanar(&adj_of(n, &e)); let mut g = G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() }; sort_edges(&mut g);
                    if np { npl += 1; check(&g, &mut u, true); } else { pl += 1; check(&g, &mut s, true); }
                    if g.e.is_empty() { continue; }
                    for p in [2, 3, 5] { for _ in 0..2 { let mut h = g.clone(); anneal(&mut h, p, n, true, 150, &mut r); for x in h.e.iter_mut() { x.2 += p * (r.below(7) as I - 3) } check(&h, if np { &mut nw } else { &mut w }, false); } } }
                tot += pl; println!("n={n}: connected planar {pl}, non-planar {npl}"); show("  planar weights 1", &s); show("  planar random integer weights", &w); show("  NON-PLANAR weights 1", &u); show("  NON-PLANAR random weights", &nw); }
            println!("connected planar graphs in total {tot}"); }
        "planar" | "multi" | "nonplanar" => {
            let mut s = Stat::default(); let mut cor: HashMap<(I, usize), usize> = HashMap::new();
            for _ in 0..num { let p = [2, 2, 3, 3, 5, 7][r.below(6)]; let n = 5 + r.below(6); let mut e = if mode == "nonplanar" { let n = n.min(8); let mut q = vec![]; for a in 0..n { for b in a + 1..n { if r.below(8) > 0 { q.push((a, b)) } } } q } else { triangulation(n, &mut r) };
                let cut = r.below(6); for _ in 0..cut { if e.len() <= 3 { break; } let i = r.below(e.len()); e.remove(i); }
                let n = if mode == "nonplanar" { n.min(8) } else { n };
                let mut g = G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() };
                let zero = r.below(2) == 0; let c = anneal(&mut g, p, 3 + r.below(6), zero, 3000, &mut r); *cor.entry((p, c)).or_insert(0) += 1;
                if mode == "multi" { sort_edges(&mut g); let mut h = expand(&g, p, &mut r); for _ in 0..r.below(3) { let v = r.below(h.n); let i = r.below(h.e.len() + 1); h.e.insert(i, (v, v, 1)); } check(&h, &mut s, true); }
                else { let q = if r.below(3) == 0 { p * p } else { p }; for x in g.e.iter_mut() { x.2 += q * (r.below(7) as I - 3) } decorate(&mut g, &mut r); sort_edges(&mut g); check(&g, &mut s, false); } }
            show(mode, &s); let mut v: Vec<_> = cor.into_iter().collect(); v.sort(); println!("   (prime, corank reached): count {v:?}"); }
        "thm5" => { // recipe on all connected non-planar simple graphs with at most num vertices, and with extra loops and multiple edges
            for n in 5..=num { for extra in 0..2 { let (mut cnt, mut k5, mut ok, mut full, mut skip) = (0, 0, 0, 0, 0);
                for mut e in classes(n) { if !connected(n, &e) || !nonplanar(&adj_of(n, &e)) { continue; }
                    if extra == 1 { for _ in 0..1 + r.below(3) { let v = r.below(n); e.push((v, v)) } for _ in 0..r.below(3) { let x = e[r.below(e.len())]; e.push(x) } }
                    e.sort_by_key(|x| x.0.max(x.1));
                    let (g, k) = recipe(n, &e, &mut r); cnt += 1; if k { k5 += 1 }
                    let d = corank(&g, 5); let t = match tutte(&g) { Some(t) => t, None => { skip += 1; continue; } };
                    if d == 3 && t[0][1].rem_euclid(5) == if k { 2 } else { 1 } { ok += 1 } else { println!("BAD {:?}", g.e) }
                    if let Some(h) = smith(red_lap(&g)) { if let Some(f) = fitt(&h, 2) { if !within(t[0][1], f) { full += 1 } } } }
                println!("n={n} extra loops/multiple edges={extra}: graphs {cnt} (via K5 {k5}); dim=3 and predicted residue {ok}; violation confirmed with full Smith form {full}; overflow {skip}"); } } }
        "k33" => { // all graphs from K33 by multiplicities with at most num edges: smallest violation of N[0,1] in Fitt_2
            let mut cur = vec![1i32; 9]; let mut res: HashMap<(usize, bool), usize> = HashMap::new(); let mut ex = vec![]; let mut tot = [0usize; 40];
            fn go(i: usize, left: i32, cur: &mut Vec<i32>, f: &mut dyn FnMut(&Vec<i32>)) { if i == 9 { f(cur); return; } for k in 0..=left { cur[i] = 1 + k; go(i + 1, left - k, cur, f); if k > 0 { cur[i] = -1 - k; go(i + 1, left - k, cur, f); } } cur[i] = 1; }
            go(0, num as i32 - 9, &mut cur, &mut |c| { let mut g = G { n: 6, e: vec![] }; let mut ed = 0; for i in 0..9 { let (a, b) = (i / 3, 3 + i % 3); let k = c[i].unsigned_abs() as usize; ed += k; if c[i] > 0 { for _ in 0..k { g.e.push((a, b, 1)) } } else { let mut x = a; for j in 0..k { let z = if j == k - 1 { b } else { g.n += 1; g.n - 1 }; g.e.push((x, z, 1)); x = z; } } }
                tot[ed] += 1; let h = smith(red_lap(&g)).unwrap(); let f2 = fitt(&h, 2).unwrap(); if f2 == 1 { return; } let t = tutte(&g).unwrap(); let bad = !within(t[0][1], f2); *res.entry((ed, bad)).or_insert(0) += 1; if bad && ex.len() < 6 { ex.push(format!("{ed} edges {c:?} h={h:?} N01={}", t[0][1])) } });
            println!("labelled multiplicity tables by edges: {:?}", &tot[9..=num]); let mut v: Vec<_> = res.into_iter().collect(); v.sort(); println!("(edges, violation): count, only those with Fitt_2 != Z: {v:?}"); for x in ex { println!("  {x}") } }
        "ex" => {
            let kn = |n: usize| { let mut e = vec![]; for b in 0..n { for a in 0..b { e.push((a, b, 1)) } } G { n, e } };
            let wheel = |k: usize| { let mut e = vec![]; for i in 0..k { e.push((0, i + 1, 1)); e.push((i + 1, (i + 1) % k + 1, 1)) } G { n: k + 1, e } };
            let mut l: Vec<(String, G)> = vec![]; for n in 3..=9 { l.push((format!("K{n}"), kn(n))) } for k in 3..=8 { l.push((format!("wheel{k}"), wheel(k))) }
            let mut e = vec![]; for a in 0..3 { for b in 3..6 { e.push((a, b, 1)) } } l.push(("K33".into(), G { n: 6, e }));
            let (c, _) = ([1, 1, -2, 2, 2, 1, 2, 2, 1], 0); let mut g = G { n: 6, e: vec![] }; for i in 0..9 { let (a, b) = (i / 3, 3 + i % 3); if c[i] > 0 { for _ in 0..c[i] { g.e.push((a, b, 1)) } } else { g.e.push((a, g.n, 1)); g.e.push((g.n, b, 1)); g.n += 1; } } l.push(("Y".into(), g));
            for (nm, a) in [("K4+K4", kn(4)), ("K5+K5", kn(5))] { let mut g = a.clone(); for &(x, y, w) in &a.e { let f = |v: usize| if v == 0 { 0 } else { v + a.n - 1 }; g.e.push((f(x), f(y), w)) } g.n = 2 * a.n - 1; l.push((nm.into(), g)); }
            for (nm, g) in l { let h = smith(red_lap(&g)).unwrap(); let t = tutte(&g).unwrap(); println!("{nm}: edges {} h={:?} N00={} N10={} N01={} N20={} N11={} N02={} f1={} c1={}", g.e.len(), h.iter().filter(|x| **x != 1).collect::<Vec<_>>(), t[0][0], t[1][0], t[0][1], t[2][0], t[1][1], t[0][2], t[1][0] + t[0][1], t[0][1] - t[1][0]); }
            // gluing of k wheels and l triangles, Section 7
            for k in 1..=3 { for q in 0..=3 { let mut g = G { n: 1, e: vec![] }; for i in 0..k + q { let b = if i < k { wheel(4) } else { kn(3) }; let o = g.n - 1; for &(x, y, w) in &b.e { let f = |v: usize| if v == 0 { 0 } else { v + o }; g.e.push((f(x), f(y), w)) } g.n += b.n - 1; } let t = tutte(&g).unwrap(); let v = |mut x: I| { let mut c = 0; while x % 3 == 0 { x /= 3; c += 1 } c }; println!("k={k} l={q}: dim {} v3(N[k,0])={} v3(N[0,k])={}", corank(&g, 3), v(t[k][0]), v(t[0][k])); } }
            // planar, 7 vertices, 12 edges, K = Z/5+Z/10, f1 = 294; and Noble-Royle at p = 2 for all planar graphs with at most 7 vertices
            let (mut found, mut lv, mut lvb) = (vec![], 0, 0); for n in 2..=7 { for e in classes(n) { if !connected(n, &e) || nonplanar(&adj_of(n, &e)) { continue; } let g = G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() }; let t = tutte(&g).unwrap(); let d = corank(&g, 2); lv += 1; for k in 0..=d.min(K) { let f: I = (0..=k).map(|c| t[c][k - c]).sum(); if f % (1 << (d - k)) != 0 { lvb += 1 } }
                if n == 7 && e.len() == 12 { let h = smith(red_lap(&g)).unwrap(); if h[4..] == [5, 10] && h[3] == 1 { found.push((t[1][0] + t[0][1], e.clone())) } } } }
            println!("Noble-Royle at p=2, planar n<=7: graphs {lv}, failures {lvb}"); println!("7 vertices, 12 edges, K=Z/5+Z/10: {found:?}");
        }
        "prop7" => { // Proposition 7 at one prime p: planar graphs, power series weights with constant terms prime to p
            let (mut done, mut skip, mut bad) = (0, 0, 0); let mut nt = [0usize; J]; let mut sharp = [0usize; J];
            while done < num { let p = [2, 3, 5][r.below(3)]; let n = 5 + r.below(6); let mut e = triangulation(n, &mut r); for _ in 0..r.below(4) { let i = r.below(e.len()); e.remove(i); }
                for _ in 0..r.below(3) { let x = e[r.below(e.len())]; e.push(x) } if r.below(3) == 0 { let v = r.below(n); e.push((v, v)) }
                if !connected(n, &e) { continue; } let mut g = G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() }; anneal(&mut g, p, 3 + r.below(6), true, 3000, &mut r);
                let mut e2 = vec![]; for &(a, b, w) in &g.e { if w % p == 0 { e2.push((a, b, 1)); e2.push((a, b, w - 1)) } else { e2.push((a, b, w)) } } g.e = e2;
                for x in g.e.iter_mut() { x.2 += p * (r.below(5) as I - 2) } sort_edges(&mut g);
                let we: Vec<(usize, usize, [I; J])> = g.e.iter().map(|&(a, b, w)| (a, b, [w, r.below(7) as I - 3, r.below(7) as I - 3, r.below(7) as I - 3])).collect();
                let (h, f) = match (smith(red_lap(&g)), fser(n, &we)) { (Some(h), Some(f)) => (h, f), _ => { skip += 1; continue; } }; done += 1;
                for j in 0..J { let need: usize = h[..h.len().saturating_sub(2 * j)].iter().map(|&x| vp(x, p)).sum(); if need > 0 { nt[j] += 1; let v = vp(f[j], p); if v < need.min(99) { bad += 1; println!("BAD {we:?} {h:?} {f:?}") } if v == need { sharp[j] += 1 } } } }
            println!("Proposition 7: tested {done}, overflow {skip}, failures {bad}; p | Fitt_(2j) for j=0..3 in {nt:?}; bound attained exactly in {sharp:?}"); }
        "list8" => { // simple connected non-planar graphs with at most num vertices where N[1,1] or N[0,2] violates the divisibility; and the p = 5 example of U4 Section 8
            for n in 5..=num { for e in classes(n) { if !connected(n, &e) || !nonplanar(&adj_of(n, &e)) { continue; } let mut g = G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() }; sort_edges(&mut g);
                let h = smith(red_lap(&g)).unwrap(); let f = fitt(&h, 4).unwrap(); if f == 1 { continue; } let t = tutte(&g).unwrap(); let bad: Vec<_> = [(2, 0), (1, 1), (0, 2)].iter().filter(|x| !within(t[x.0][x.1], f)).cloned().collect();
                println!("n={n} edges {} missing from K_n {:?} h={h:?} Fitt_4={f} N20={} N11={} N02={} violations {bad:?}", e.len(), (0..n).flat_map(|b| (0..b).map(move |a| (a, b))).filter(|x| !e.contains(x)).collect::<Vec<_>>(), t[2][0], t[1][1], t[0][2]); } }
            let g = G { n: 7, e: vec![(0,1,1),(0,2,1),(2,3,1),(1,3,1),(0,3,1),(1,2,1),(0,4,1),(0,2,1),(3,5,1),(0,3,1),(3,6,1),(0,1,1)] }; let t = tutte(&g).unwrap(); println!("example for p=5: h={:?} f_1={}", smith(red_lap(&g)).unwrap(), t[1][0] + t[0][1]); }
        "prime23" => { // Section 2 (prime 3), Paper F's remark at 2, Noble-Royle at 2, Jaeger-type weights 1, planar graphs
            let mut b = [0usize; 4]; let mut tested = 0; let mut hist: HashMap<(usize, usize), usize> = HashMap::new();
            let mut one = |g: &G| { let t = match tutte(g) { Some(t) => t, None => return }; tested += 1; let d = corank(g, 3); let d2 = corank(g, 2); *hist.entry((d2, d)).or_insert(0) += 1;
                for j in 0..=K { let c = cj(&t, j); let v = vp(c, 3); if 2 * v + j < d.min((d + 1) / 2 + 2) { b[0] += 1 } if j == 0 && v < d || j >= 1 && 2 * j <= d && v + 2 * j < d + 1 { b[1] += 1 }
                    if j <= d2 && vp(c, 2) + j < d2 { b[2] += 1 } let f: I = (0..=j).map(|c| t[c][j - c]).sum(); if j <= d2 && vp(f, 2) + j < d2 { b[3] += 1 } } };
            for n in 1..=8 { for e in classes(n) { if connected(n, &e) && !nonplanar(&adj_of(n, &e)) { let mut g = G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() }; sort_edges(&mut g); one(&g) } } }
            for _ in 0..num { let p = 2 + r.below(2) as I; let n = 5 + r.below(6); let e = triangulation(n, &mut r); let mut g = G { n, e: e.iter().map(|&(a, b)| (a, b, 1)).collect() }; anneal(&mut g, p, 3 + r.below(6), true, 3000, &mut r); sort_edges(&mut g); let h = expand(&g, p, &mut r); if comps(&h).0 == 1 { one(&h) } }
            println!("planar, weights 1: tested {tested}; failures: 2v3(c_j)+j >= min(d,ceil(d/2)+2): {}, v3(c_0)>=d and v3(c_j)>=d-2j+1: {}, 2^(d2-j) | c_j: {}, Noble-Royle 2^(d2-k) | f_k: {}", b[0], b[1], b[2], b[3]); let mut v: Vec<_> = hist.into_iter().collect(); v.sort(); println!("(d2,d3): count {v:?}"); }
        _ => panic!() }
}
