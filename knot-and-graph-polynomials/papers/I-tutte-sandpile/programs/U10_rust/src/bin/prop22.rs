//! Is Noble-Royle's Proposition 22 true as stated (only H is assumed to have the LV property)?
//! H runs over the file, G is H with two new parallel edges between vertices x and y (move K3 leads from G to H).
use u10::*;
fn parse(s: &str) -> Graph { let b = s.as_bytes(); let n = (b[0] - 63) as usize; let mut e = vec![]; let mut k = 0; for j in 1..n { for i in 0..j { if (b[1 + k / 6] - 63) >> (5 - k % 6) & 1 == 1 { e.push((i, j)) } k += 1 } } Graph { n, e } }
fn lv(g: &Graph) -> (usize, Option<usize>) { let b = vals(g, 2).iter().filter(|x| **x > 0).count(); let t = ntable(g, b); (b, (0..=b).find(|&k| vp(ski(&t, k, 0), 2) < (b - k) as u32)) }
fn main() { let mut c = 0u64; let mut ex = vec![]; for l in std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap().lines() { let h = parse(l); if h.e.len() < 14 || lv(&h).1.is_some() { continue }
    for x in 0..h.n { for y in x + 1..h.n { let mut g = h.clone(); g.e.push((x, y)); g.e.push((x, y)); c += 1; let r = lv(&g); if r.1.is_some() { ex.push(format!("{l} with doubled {x}{y}: b(H)={} b(G)={} G fails at k={:?} {:?}", lv(&h).0, r.0, r.1, g)) } } } }
    println!("{c} pairs, G without the LV property although H has it: {}", ex.len()); for x in ex.iter().take(3) { println!("  {x}") } }
