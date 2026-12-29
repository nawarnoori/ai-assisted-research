// Claim A2 on links with vanishing Milnor invariants by construction, with 2, 3, 4 components;
// and an additional statement for links with linking numbers 0 only (family 9).
// usage: R6_t2_many <seed> <family> <trials>
include!("R6_core.rs");
use std::collections::{BTreeMap,HashSet};
fn random_string_link(g:&mut Rng,n:usize)->Vec<Ev>{ // pure string link with cups and caps; closed components are rejected later
 let mut r=vec![];let mut w=n;let mut k=0;let nx=5+g.below(10);
 while k<nx{let z=g.below(100);if w<n+4&&z<14{r.push(Cup(g.below(w+1)));w+=2;}else if w>n&&z<28{r.push(Cap(g.below(w-1)));w-=2;}else{r.push(X(g.below(w-1),if g.p(0.5){1}else{-1}));k+=1;}}
 while w>n{r.push(Cap(g.below(w-1)));w-=2;} r}
fn infect(g:&mut Rng,d:&[Ev],hmax:usize)->Option<Vec<Ev>>{ // ties h neighbouring strands at a random level into a random 2-bridge knot, framing 0
 let mut w=vec![0usize];for e in d{let x=*w.last().unwrap();w.push(match e{Cup(_)=>x+2,Cap(_)=>x-2,_=>x});}
 for _ in 0..50{let c=g.below(d.len()+1);if w[c]<2{continue;}let h=2+g.below(hmax-1);if h>w[c]||w[c]+2*h>18{continue;}let q=g.below(w[c]-h+1);let k=long2b(g,2)?;let mut e=d[..c].to_vec();e.extend(shift(&par0(&k,h),q));e.extend_from_slice(&d[c..]);return Some(e);} None}
fn main(){let a:Vec<u64>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect();let mut g=Rng(a[0]*7000003+a[1]);let r8=root8();
 let mut cnt:BTreeMap<(usize,String),usize>=BTreeMap::new();let mut set=HashSet::new();let (mut n,mut bad,mut t4,mut not256,mut m8,mut opt64)=(0,0,0,0,0,0);
 for _ in 0..a[2]{
  let mut d:Vec<Ev>;let mut slice=false;
  match a[1]{
  1=>{ // string link times its inverse up to concordance, closed: slice
    let m=2+g.below(3);let s=random_string_link(&mut g,m);let mut w=s.clone();w.extend(vflip(&s));d=closure(m,&w);slice=true;if info(&d,0).nc!=m{continue;}}
  2=>{ // k conjugates of band generators in a braid on n strands with n-k components: n discs joined by k bands, ribbon
    let nn=4+g.below(3);let mu=2+g.below((nn-2).min(3));let k=nn-mu;let mut w=vec![];for _ in 0..k{let c:Vec<Ev>=(0..1+g.below(6)).map(|_|X(g.below(nn-1),if g.p(0.5){1}else{-1})).collect();w.extend_from_slice(&c);w.push(X(g.below(nn-1),if g.p(0.5){1}else{-1}));w.extend(vflip(&c));}
    d=closure(nn,&w);slice=true;if info(&d,0).nc!=mu{continue;}}
  3=>{ // trivial link (possibly drawn with crossings) with one or two infections
    let m=2+g.below(3);let mut w=vec![];for _ in 0..g.below(3){let c:Vec<Ev>=(0..1+g.below(5)).map(|_|X(g.below(m-1),if g.p(0.5){1}else{-1})).collect();w.extend_from_slice(&c);w.extend(vflip(&c));}
    d=closure(m,&w);for _ in 0..1+g.below(2){d=match infect(&mut g,&d,m.min(4)){Some(x)=>x,None=>d};}}
  4=>{ // Bing double of a knot; second Bing doubling or parallels by cabling and infection
    let k=match long2b(&mut g,2){Some(k)=>k,None=>continue};d=vec![Cup(0),Cup(2),X(1,1),X(1,1)];d.extend(par0(&k,2));d.extend([X(1,-1),X(1,-1),Cap(0),Cap(0)]);
    if g.p(0.4){ // a parallel of every component: blackboard framing of a component without self-crossings is 0, except inside par0, where it is corrected
      let base=vec![Cup(0),Cup(2),X(1,1),X(1,1)];let mut b=cable(&base,2);b.extend(par0(&k,4));b.extend(cable(&[X(1,-1),X(1,-1),Cap(0),Cap(0)],2));d=b;}
    else if g.p(0.5){if let Some(x)=infect(&mut g,&d,3){d=x;}}}
  5=>{ // ribbon link from family 1 with an infection
    let m=2+g.below(2);let s=random_string_link(&mut g,m);let mut w=s.clone();w.extend(vflip(&s));d=closure(m,&w);if info(&d,0).nc!=m{continue;}d=match infect(&mut g,&d,3){Some(x)=>x,None=>continue};}
  10=>{ // like 9: one or two copies of the braid (b) of the paper (a_3=+-4) placed in a braid with 5 or 6 strands, conjugated, times conjugates of band generators
    let nn=5+g.below(2);let mut w=vec![];for _ in 0..1+g.below(2){let c:Vec<Ev>=(0..g.below(6)).map(|_|X(g.below(nn-1),if g.p(0.5){1}else{-1})).collect();let mut b=br(&[1,-3,-2,3,1,-2,-3,1,2,2]);if g.p(0.5){b=vflip(&b);}w.extend_from_slice(&c);w.extend(shift(&b,g.below(nn-3)));w.extend(vflip(&c));}
    if g.p(0.5){let c:Vec<Ev>=(0..1+g.below(5)).map(|_|X(g.below(nn-1),if g.p(0.5){1}else{-1})).collect();w.extend_from_slice(&c);w.push(X(g.below(nn-1),if g.p(0.5){1}else{-1}));w.extend(vflip(&c));}
    d=closure(nn,&w);if info(&d,0).nc<3||!det_zero(&d,r8){continue;}}
  _=>{ // 9: links with linking numbers 0 and full order of V at t=-1; Milnor invariants not controlled. Braids, or trivial-looking braids with 4-moves
    let nn=3+g.below(3);let w:Vec<Ev>=(0..nn+3+g.below(14)).map(|_|X(g.below(nn-1),if g.p(0.5){1}else{-1})).collect();d=closure(nn,&w);if info(&d,0).nc<3||!det_zero(&d,r8){continue;}}
  }
  assert!(width_ok(&d));if d.len()>260{continue;}
  let f=info(&d,0);let mu=f.nc;if mu<2||mu>4{continue;}
  if (0..mu).any(|x|(0..x).any(|y|lk(&f,x,y)!=0)){assert!(a[1]>=9,"linking number");continue;}
  let full=(1u32<<mu)-1;
  if a[1]>=9{ // additional statement: lk=0 and W a Laurent polynomial => W - prod V = (t-1)^3(t^2+t+1)(t^2+1) Q, Q(1)=sum a_3/4
    let w=match w_poly(&d,&f){Some(w)=>w,None=>continue};let mut v=Poly::mono(1,0);let mut s=0;
    for c in 0..mu{let k=sub(&d,&f,1<<c);v=v.mul(&w_poly(&k,&info(&k,0)).unwrap());for b in 0..c{let k=sub(&d,&f,1<<c|1<<b);s+=a3(&info(&k,0));}}
    let q=w.add(&v,-1).div(&p(&[-1,1]).pow(3).mul(&p(&[1,1,1])).mul(&p(&[1,0,1])));
    n+=1;match q{Some(q)=>{if 4*q.at_pm1(1)!=s{bad+=1;println!("FAILS {:?}",d);}}None=>{bad+=1;println!("NO DIVISION {:?}",d);}}
    let mut key=w.c.clone();key.push(s);set.insert(key);*cnt.entry((mu,format!("sum a3 = {}",s))).or_insert(0)+=1;continue;}
  let mut wt:Vec<Poly>=vec![Poly::mono(1,0);1<<mu];let mut ok=true;
  for t in 1..=full{let k=if t==full{d.clone()}else{sub(&d,&f,t)};match w_poly(&k,&info(&k,0)){Some(w)=>wt[t as usize]=w,None=>{ok=false;}}}
  if !ok{bad+=1;println!("W NOT A LAURENT POLYNOMIAL {:?}",d);continue;}
  n+=1;let pr=|t:u32|{let mut v=Poly::mono(1,0);for c in 0..mu{if t>>c&1==1{v=v.mul(&wt[1<<c]);}}v};
  let c0=p(&[1,1,1]).mul(&p(&[1,0,1]));let um=p(&[-1,1]);
  for s in 1..=full{let sz=s.count_ones();if sz<2{continue;}let mut y=Poly::zero();let mut y1=Poly::mono(1,0);
   for t in 0..=s{if t&!s==0{let sg=if (sz-t.count_ones())%2==0{1}else{-1};y=y.add(&wt[t as usize],sg);}}
   for c in 0..mu{if s>>c&1==1{y1=y1.mul(&wt[1<<c].add(&Poly::mono(1,0),-1));}}
   let e=y.add(&y1,-1);if e.div(&um.pow(2*sz as usize).mul(&c0)).is_none(){bad+=1;println!("A2 DIVISION FAILS S={} {:?}",s,d);}
   let ev=e.at_pm1(-1);*cnt.entry((sz as usize,format!("2-adic valuation of (Y_S-Y'_S)(-1): {}",if ev==0{"zero".into()}else{ev.trailing_zeros().to_string()}))).or_insert(0)+=1;}
  let wl=wt[full as usize].at_pm1(-1);let v=pr(full).at_pm1(-1);let mut r=wl-v;if r%32!=0{bad+=1;println!("MOD 32 FAILS {:?}",d);} if r%64!=0{opt64+=1;}
  for x in 0..mu{for y in 0..x{let t=1u32<<x|1<<y;r-=wt[t as usize].at_pm1(-1)-pr(t).at_pm1(-1);}}
  if mu>2{t4+=(r!=0) as usize;if r%128!=0{bad+=1;println!("MOD 128 FAILS {:?}",d);}if r%256!=0{not256+=1;}}
  if (wl-1).rem_euclid(8)!=0{m8+=1;if slice{bad+=1;println!("MOD 8 FAILS FOR SLICE {:?}",d);}}
  let mut key=wt[full as usize].c.clone();key.push(v);key.push(mu as i64);set.insert(key);}
 println!("seed {} family {} trials {}: links {}, distinct {}, failures {}",a[0],a[1],a[2],n,set.len(),bad);
 println!(" W(-1)-prod not 0 mod 64: {}; Theorem 4 sides differ: {}, not 0 mod 256: {}; W(-1) not 1 mod 8: {}",opt64,t4,not256,m8);
 for (k,x) in cnt{println!("   |S| or mu = {}  {}: {}",k.0,k.1,x);}
}
