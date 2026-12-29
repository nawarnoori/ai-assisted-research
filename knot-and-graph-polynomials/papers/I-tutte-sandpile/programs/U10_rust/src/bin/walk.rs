//! usage: walk <mode planar|reducible> <steps per chain> <chains> <max edges> <seed>
use u10::*; use std::sync::{Arc, Mutex, atomic::*}; use std::collections::{HashSet, hash_map::DefaultHasher}; use std::hash::{Hash, Hasher};
#[derive(Default)] struct St { seen: HashSet<u64>, byb: [u64; 16], fb: Vec<String>, conj_by: [u64; 16], conj4: u64, conj8: u64, fc: Vec<String>, dense: u64, tight: u64,
  p3: [u64; 12], f3: Vec<String>, ratio: [[[u64; 14]; 14]; 14], d2: [u64; 14], elem: Vec<(Vec<Vec<i128>>, Vec<u32>)> , maxe: usize}
fn score(g: &Graph, obj: usize) -> f64 { match obj {
    0 => vals(g, 2).iter().filter(|x| **x > 0).count() as f64 * 2.0,
    1 => vals(g, 2).iter().map(|x| (*x).min(3) as f64).sum::<f64>(),
    2 => vals(g, 2).iter().filter(|x| **x > 1).count() as f64 * 3.0,
    3 => vals(g, 3).iter().filter(|x| **x > 0).count() as f64 * 3.0,
    4 => vals(g, 5).iter().filter(|x| **x > 0).count().min(2) as f64 * 3.0,
    _ => vals(g, 7).iter().filter(|x| **x > 0).count().min(2) as f64 * 3.0 } }
/// loops, multiple edges and vertices of degree at most 2: chains with an odd number pay for these
fn plain(g: &Graph) -> f64 { let mut e: Vec<_> = g.e.iter().map(|&(a, b)| (a.min(b), a.max(b))).collect(); e.sort(); let l = e.len(); e.dedup(); e.retain(|x| x.0 != x.1); let mut d = vec![0; g.n]; for &(a, b) in &g.e { d[a] += 1; d[b] += 1 } (l - e.len() + d.iter().filter(|x| **x <= 2).count()) as f64 }
fn test(g: &Graph, planar: bool, st: &Mutex<St>) {
    let v2 = vals(g, 2); let b = v2.iter().filter(|x| **x > 0).count(); let v3 = vals(g, 3); let d3 = v3.iter().filter(|x| **x > 0).count();
    let d5 = vals(g, 5).iter().filter(|x| **x > 0).count(); let d7 = vals(g, 7).iter().filter(|x| **x > 0).count();
    if b < 2 && d3 < 2 && d5 != 2 && d7 != 2 { return }
    let t = ntable(g, b.max(d3 / 2).max(1)); assert_eq!(vp(t[0][0], 2), v2.iter().sum::<u32>());
    let mut h = DefaultHasher::new(); t.hash(&mut h); v2.hash(&mut h); v3.hash(&mut h); g.e.len().hash(&mut h); g.n.hash(&mut h); let h = h.finish();
    if !st.lock().unwrap().seen.insert(h) { return }
    let fb = thm_b(&t, b); let fc = conj(&t, &v2);
    let mut s = st.lock().unwrap(); s.maxe = s.maxe.max(g.e.len());
    if b >= 2 { s.byb[b.min(15)] += 1; if let Some(x) = fb { if s.fb.len() < 5 { s.fb.push(format!("{:?} {:?}", x, g)) } }
        let simple = { let mut e: Vec<_> = g.e.iter().map(|&(a, b)| (a.min(b), a.max(b))).collect(); e.sort(); let l = e.len(); e.dedup(); e.len() == l && g.e.iter().all(|x| x.0 != x.1) };
        if simple { s.dense += 1 }
        for k in 0..=b { for i in 0..=k { if k + i < b && vp(ski(&t, k, i), 2) == (b - k - i) as u32 && i > 0 { s.tight += 1 } } }
        s.conj_by[b.min(15)] += 1; let r = v2.len(); if r >= 3 && v2[r - 3] >= 2 { s.conj4 += 1 } if r >= 5 && v2[r - 5] >= 2 { s.conj8 += 1 }
        if let Some(x) = fc { if s.fc.len() < 5000 { s.fc.push(format!("{:?} vals {:?} {:?}", x, v2.iter().filter(|x| **x > 0).collect::<Vec<_>>(), g)) } }
        if planar && s.elem.len() < 1500 && g.e.len() <= 24 { s.elem.push((ntable(g, 6), v2.clone())) } }
    if planar { if d3 >= 2 { s.p3[d3.min(11)] += 1; for k in 1..=d3 / 2 { let x: i128 = (0..=k).map(|c| if c % 2 == 1 { -t[c][k - c] } else { t[c][k - c] }).sum(); if vp(x, 3) < (d3 - 2 * k + 1) as u32 { s.f3.push(format!("k={} d={} {:?}", k, d3, g)) } } }
        for (p, d) in [(3, d3), (5, d5), (7, d7)] { if d == 2 { s.d2[p] += 1; let (x, y) = ((t[1][0] % p as i128) as usize, (t[0][1] % p as i128) as usize); s.ratio[p][x][y] += 1 } } }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let planar = a[1] == "planar"; let steps: usize = a[2].parse().unwrap(); let chains: usize = a[3].parse().unwrap(); let me: usize = a[4].parse().unwrap(); let seed: u64 = a[5].parse().unwrap();
    let st = Arc::new(Mutex::new(St::default())); let nx = Arc::new(AtomicUsize::new(0)); let mut hs = vec![];
    for _ in 0..14 { let (st, nx) = (st.clone(), nx.clone()); hs.push(std::thread::spawn(move || loop {
        let c = nx.fetch_add(1, Ordering::Relaxed); if c >= chains { return } let mut r = Rng(seed * 1000003 + 77 * c as u64 + 1); for _ in 0..20 { r.next(); }
        let obj = if planar { c / 3 % 6 } else { c / 3 % 3 }; let pay = [0.0, 0.8, 1.5][c % 3]; let lim = 10 + r.below(me - 9);
        if planar { let mut p = Plane::edge(); let mut sc = 0.0;
            for _ in 0..steps { let mut q = p.clone(); let nd = q.at.len(); let k = 1 + r.below(3);
                for _ in 0..k { let nd = q.at.len(); if nd == 0 { break } match r.below(8) {
                    0 | 1 => { let x = r.below(nd); let f = q.face(x); let y = f[r.below(f.len())]; if x != y && q.at[x] != q.at[y] { q.insert(x, y) } }
                    2 => { if q.nv < 17 { let e = r.below(nd / 2); let x = q.pendant(2 * e); let f = q.face(x); let y = f[r.below(f.len())]; if q.at[y] != q.at[x] { q.insert(x, y) } } }
                    3 => { let e = r.below(nd / 2); let mut z = q.clone(); if z.m() > 1 { z.delete(e); if components(&z.graph()) == 1 { q = z } } }
                    4 => { let e = r.below(nd / 2); if q.at[2 * e] != q.at[2 * e + 1] && q.m() > 2 { q.contract(e) } }
                    5 | 6 => { if q.nv < 17 { let x = r.below(nd); q.delta_y(x); } }
                    _ => { let w = r.below(q.nv); q.y_delta(w); } } }
                let _ = nd; if q.m() < 2 { continue } debug_assert!(q.ok()); if q.m() % 7 == 0 { assert!(q.ok()) }
                let g = q.graph(); let s2 = score(&g, obj) - 0.35 * (g.e.len() as f64 - lim as f64).max(0.0) - pay * plain(&g); if g.e.len() > me { continue }
                if s2 >= sc || r.unit() < ((s2 - sc) / 0.7).exp() { p = q; sc = s2; test(&g, true, &st) } }
        } else { // known reducible start, moves that keep reducibility
            let mut g = if r.below(2) == 0 { let mut e = vec![]; for i in 0..5 { for j in i + 1..5 { e.push((i, j)) } } Graph { n: 5, e } } else { Graph { n: 6, e: (0..9).map(|i| (i / 3, 3 + i % 3)).collect() } }; let mut sc = 0.0;
            for _ in 0..steps { let mut q = g.clone(); for _ in 0..1 + r.below(3) { let m = q.e.len(); let i = r.below(m); let (x, y) = q.e[i]; match r.below(9) {
                    0 => q.e.push((x, y)),
                    1 => { if q.n < 17 { q.e[i] = (x, q.n); q.e.push((q.n, y)); q.n += 1 } }
                    2 => { if m > 9 { let mut z = q.clone(); z.e.swap_remove(i); if components(&z) == 1 { q = z } } }
                    3 => { if m > 9 && x != y { q.e.swap_remove(i); let l = q.n - 1; for e in q.e.iter_mut() { for t in [&mut e.0, &mut e.1] { if *t == y { *t = x } } } for e in q.e.iter_mut() { for t in [&mut e.0, &mut e.1] { if *t == l { *t = y } } } if x == l { for _ in 0..0 {} } q.n -= 1 } }
                    4 | 5 | 6 => { if q.n < 17 && x != y { // triangle through edge i
                        let mut c = vec![]; for j in 0..m { for k in j + 1..m { let (a, b) = (q.e[j], q.e[k]); for (a, b) in [(a, b), (b, a)] { let oa = if a.0 == x { a.1 } else if a.1 == x { a.0 } else { continue }; let ob = if b.0 == y { b.1 } else if b.1 == y { b.0 } else { continue }; if oa == ob && oa != x && oa != y { c.push((j, k, oa)) } } } }
                        if !c.is_empty() { let (j, k, z) = c[r.below(c.len())]; let mut id = [i, j, k]; id.sort(); for &t in id.iter().rev() { q.e.remove(t); } for t in [x, y, z] { q.e.push((q.n, t)) } q.n += 1 } } }
                    _ => { let w = r.below(q.n); let inc: Vec<usize> = (0..m).filter(|&j| q.e[j].0 == w || q.e[j].1 == w).collect(); if inc.len() == 3 { let nb: Vec<usize> = inc.iter().map(|&j| q.e[j].0 + q.e[j].1 - w).collect(); if nb[0] != nb[1] && nb[1] != nb[2] && nb[0] != nb[2] && !nb.contains(&w) {
                        for &t in inc.iter().rev() { q.e.remove(t); } q.e.push((nb[0], nb[1])); q.e.push((nb[1], nb[2])); q.e.push((nb[0], nb[2])); let l = q.n - 1; for e in q.e.iter_mut() { for t in [&mut e.0, &mut e.1] { if *t == l { *t = w } } } q.n -= 1 } } } } }
                if q.e.len() > me { continue } let s2 = score(&q, obj) - 0.35 * (q.e.len() as f64 - lim as f64).max(0.0) - pay * plain(&q);
                if s2 >= sc || r.unit() < ((s2 - sc) / 0.7).exp() { g = q; sc = s2; test(&g, false, &st) } } }
    })) } for h in hs { h.join().unwrap() }
    let s = st.lock().unwrap(); println!("mode {} : distinct cases {} , largest number of edges {}", a[1], s.seen.len(), s.maxe);
    println!("Theorem B: tested by b (index = b, last = 15 or more) {:?}\n   of these without loops and multiple edges {}; equality in some condition with i>0: {} times; FAILURES {} {:?}", s.byb, s.dense, s.tight, s.fb.len(), s.fb.first());
    println!("Conjecture: with 4 | third largest 2-part {}, with 4 | fifth largest {}, FAILURES {}", s.conj4, s.conj8, s.fc.len()); for x in s.fc.iter().take(4) { println!("   {x}") }
    if planar { println!("p=3 signed sums: tested by d {:?} FAILURES {} {:?}", s.p3, s.f3.len(), s.f3.first());
        for p in [3usize, 5, 7] { let mut good = vec![]; for (rn, x, y) in std::iter::once(("N01 alone".to_string(), 0, 1)).chain((0..p).map(|q| (format!("N10+{}N01", q), 1, q))) { let bad: u64 = (0..p).flat_map(|i| (0..p).map(move |j| (i, j))).filter(|&(i, j)| (x * i + y * j) % p != 0).map(|(i, j)| s.ratio[p][i][j]).sum(); if bad == 0 { good.push(rn) } } println!("p={p}: {} planar cases with d=2; combinations always divisible by p: {:?}", s.d2[p], good) }
        // one-point unions: product of tables, union of the invariant factors
        let mut n = 0u64; let mut f = 0u64; let mut fb = 0u64; for i in 0..s.elem.len() { for j in i..s.elem.len() { let (a, b) = (&s.elem[i], &s.elem[j]); let mut v: Vec<u32> = a.1.iter().chain(b.1.iter()).cloned().collect(); v.sort(); let mut t = vec![vec![0i128; 7]; 7];
            for c in 0..7 { for m in 0..7 - c { for c1 in 0..=c { for m1 in 0..=m { t[c][m] += a.0[c1][m1] * b.0[c - c1][m - m1] } } } } let bb = v.iter().filter(|x| **x > 0).count(); n += 1; if conj(&t, &v).is_some() { f += 1 } if thm_b(&t, bb).is_some() { fb += 1 } } } println!("one-point unions of two of the planar graphs: {n}, conjecture fails {f}, Theorem B fails {fb}") }
}
