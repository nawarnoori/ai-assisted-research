//! usage: planar_file <graph6 file of planar graphs>: Theorem B, the conjecture, the p=3 statement; then grids, cylinders and wheels.
use u10::*;
fn parse(s: &str) -> Graph { let b = s.as_bytes(); let n = (b[0] - 63) as usize; let mut e = vec![]; let mut k = 0; for j in 1..n { for i in 0..j { if (b[1 + k / 6] - 63) >> (5 - k % 6) & 1 == 1 { e.push((i, j)) } k += 1 } } Graph { n, e } }
fn go(g: &Graph) -> (usize, Vec<u32>, bool, bool, usize, bool) { let v = vals(g, 2); let b = v.iter().filter(|x| **x > 0).count(); let d = vals(g, 3).iter().filter(|x| **x > 0).count();
    let t = ntable(g, b.max(d / 2)); assert_eq!(vp(t[0][0], 2), v.iter().sum::<u32>());
    let bad3 = (1..=d / 2).any(|k| vp((0..=k).map(|c| if c % 2 == 1 { -t[c][k - c] } else { t[c][k - c] }).sum(), 3) < (d - 2 * k + 1) as u32);
    (b, v.iter().filter(|x| **x > 0).cloned().collect(), thm_b(&t, b).is_some(), conj(&t, &v).is_some(), d, bad3) }
fn main() { let f = std::env::args().nth(1).unwrap(); let (mut n, mut byb, mut byd, mut f1, mut f2, mut f3) = (0, [0; 16], [0; 16], 0, 0, 0);
    for l in std::fs::read_to_string(f).unwrap().lines() { let r = go(&parse(l)); n += 1; byb[r.0] += 1; byd[r.4] += 1; f1 += r.2 as u32; f2 += r.3 as u32; f3 += r.5 as u32 }
    println!("{n} planar graphs; by b {:?}; by d_3 {:?}; failures: Theorem B {f1}, conjecture {f2}, p=3 {f3}", byb, byd);
    let (mut c, mut bad, mut mb) = (0, 0, 0); let mut out = vec![];
    for a in 2..8 { for l in a..9 { for cyl in 0..2 { if cyl == 1 && a < 3 { continue }
        for apex in 0..2 { if a + cyl > 7 || a * l > 50 { continue } let id = |i: usize, j: usize| i * a + j; let mut e = vec![]; for i in 0..l { for j in 0..a { if j + 1 < a { e.push((id(i, j), id(i, j + 1))) } else if cyl == 1 { e.push((id(i, j), id(i, 0))) } if i + 1 < l { e.push((id(i, j), id(i + 1, j))) } } }
            let mut n = a * l; if apex == 1 { for j in 0..a { e.push((id(0, j), n)) } n += 1 } let g = Graph { n, e }; if g.e.len() > 100 { continue }
            let r = go(&g); c += 1; mb = mb.max(r.0); if r.2 || r.3 || r.5 { bad += 1 } if r.0 >= 5 { out.push(format!("{}x{}{}{}: 2-parts {:?}", a, l, if cyl == 1 { " cylinder" } else { "" }, if apex == 1 { "+vertex" } else { "" }, r.1)) } } } } }
    println!("grids and cylinders: {c}, largest b {mb}, any failure {bad}"); for x in out { println!("  {x}") } }
