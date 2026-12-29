// Independent library for the referee's checks. Jones polynomial of a closed braid in the diagram basis of the
// Temperley-Lieb algebra; H from the colouring relations of the diagram (one unknown for each arc).
use std::collections::HashMap;
pub type P = Vec<i128>;
pub struct Rng(pub u64);
impl Rng { pub fn n(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0 }
  pub fn r(&mut self,m:usize)->usize{ (self.n()>>11) as usize % m } }
pub struct TL { pub n:usize, pub d:Vec<Vec<u8>>, pub act:Vec<Vec<(usize,bool)>>, pub par:Vec<u8>, pub loops:Vec<usize> }
impl TL { pub fn new(n:usize)->TL{
  // points 0..n-1 bottom, n..2n-1 top; e_i acts on the top
  let mut id=vec![0u8;2*n]; for i in 0..n { id[i]=(n+i) as u8; id[n+i]=i as u8; }
  let mut ix:HashMap<Vec<u8>,usize>=HashMap::new(); ix.insert(id.clone(),0);
  let mut d=vec![id]; let mut par=vec![0u8]; let mut act:Vec<Vec<(usize,bool)>>=vec![]; let mut k=0;
  while k<d.len(){ let mut row=vec![]; for i in 0..n.saturating_sub(1) { let a=n+i; let b=n+i+1; let c=d[k].clone();
      if c[a] as usize==b { row.push((k,true)); continue; }
      let (p,q)=(c[a] as usize,c[b] as usize); let mut e=c; e[p]=q as u8; e[q]=p as u8; e[a]=b as u8; e[b]=a as u8;
      let j=*ix.entry(e.clone()).or_insert_with(||{ d.push(e); par.push(1-par[k]); d.len()-1 });
      assert!(par[j]!=par[k]); row.push((j,false)); }
    act.push(row); k+=1; }
  let loops=d.iter().map(|c|{ let mut s=vec![false;2*n]; let mut l=0; for st in 0..2*n { if s[st]{continue;} l+=1; let mut u=st;
      loop { s[u]=true; let v=c[u] as usize; s[v]=true; u=if v<n {v+n} else {v-n}; if s[u]{break;} } } l }).collect();
  TL{n,d,act,par,loops} } }
#[derive(Clone,Copy)] pub enum L { S(i32), H(usize) } // braid letter, or h_i=-s e_i (i from 1)
// xm=true: polynomials in x=t+1 cut off after len terms; xm=false: polynomials in t
fn mt(f:&P,xm:bool)->P{ let mut g=vec![0;f.len()]; for i in 1..f.len(){g[i]=f[i-1];} if xm { for i in 0..f.len(){ g[i]=g[i].wrapping_sub(f[i]); } } g }
fn mx(f:&P,xm:bool)->P{ let mut g=vec![0;f.len()]; for i in 1..f.len(){g[i]=f[i-1];} if !xm { for i in 0..f.len(){ g[i]=g[i].wrapping_add(f[i]); } } g }
pub fn jones(tl:&TL,w:&[L],len:usize,xm:bool)->(P,usize){
  let nd=tl.d.len(); let mut v:Vec<Option<P>>=vec![None;nd]; let mut o=vec![0i128;len]; o[0]=1; v[0]=Some(o);
  for &l in w { let (i,inv,h)=match l { L::S(a)=>(a.unsigned_abs() as usize,a<0,false), L::H(a)=>(a,false,true) };
    let mut u:Vec<Option<P>>=vec![None;nd];
    let mut add=|j:usize,f:&P,sg:i128| match &mut u[j]{ Some(g)=>for a in 0..len {g[a]=g[a].wrapping_add(sg.wrapping_mul(f[a]));}, None=>u[j]=Some(f.iter().map(|z|sg.wrapping_mul(*z)).collect()) };
    for k in 0..nd { if let Some(f)=&v[k] {
      if !h { if inv { add(k,&mt(f,xm),1) } else { add(k,f,1) } }
      let sg= if h {-1} else {1}; let (j,lp)=tl.act[k][i-1];
      if lp { add(j,&mx(f,xm),-sg) } else if tl.par[k]==0 { add(j,f,sg) } else { add(j,&mt(f,xm),sg) } } }
    v=u; }
  let mut r=vec![0i128;len]; let mut p0=None;
  for k in 0..nd { if let Some(f)=&v[k] { let l=tl.loops[k]; let e=tl.par[k] as usize+tl.n-l; // s^e after the factor s^(n-1)
      let p=e%2; if let Some(q)=p0 {assert!(q==p)} p0=Some(p); let mut g=f.clone();
      for _ in 0..(e-p)/2 {g=mt(&g,xm);} for _ in 0..l-1 {g=mx(&g,xm);} let sg= if (l-1)%2==1 {-1} else {1};
      for a in 0..len { r[a]=r[a].wrapping_add(g[a].wrapping_mul(sg)); } } }
  (r,p0.unwrap_or(0)) }
// invariant factors of coker of the colouring matrix; returns sorted list, 0 = infinite, one Z removed
pub fn homology(n:usize,w:&[L])->Option<Vec<i128>>{
  let mut na=n; let mut cur:Vec<usize>=(0..n).collect(); let mut rows:Vec<Vec<(usize,i128)>>=vec![];
  for &l in w { match l { L::S(a)=>{ let i=a.unsigned_abs() as usize-1; let (x,y)=(cur[i],cur[i+1]);
        // the over strand keeps its colour and changes place
        let (ov,un)= if a>0 {(x,y)} else {(y,x)}; let nw=na; na+=1; rows.push(vec![(ov,2),(un,-1),(nw,-1)]);
        if a>0 {cur[i]=nw;cur[i+1]=ov;} else {cur[i]=ov;cur[i+1]=nw;} },
      L::H(i)=>{ rows.push(vec![(cur[i-1],1),(cur[i],-1)]); cur[i-1]=na;cur[i]=na;na+=1; } } }
  for i in 0..n { if cur[i]!=i { rows.push(vec![(cur[i],1),(i,-1)]); } }
  let mut m:Vec<Vec<i128>>=rows.iter().map(|r|{let mut v=vec![0i128;na]; for &(a,b) in r {v[a]+=b;} v}).collect();
  let mut cols:Vec<usize>=(0..na).collect(); let mut fac=vec![];
  loop { m.retain(|r|cols.iter().any(|&c|r[c]!=0)); if m.is_empty(){break;}
    // pivot: smallest absolute value, then sparsest row
    let mut b=(i128::MAX,usize::MAX,0,0); for (ri,r) in m.iter().enumerate(){ let nz=cols.iter().filter(|&&c|r[c]!=0).count(); for &c in &cols { if r[c]!=0 { let k=(r[c].abs(),nz,ri,c); if k<b {b=k;} } } }
    let (pv,_,ri,c)=b; let pr=m[ri].clone(); let p=pr[c]; let mut clean=true;
    for k in 0..m.len(){ if k==ri||m[k][c]==0 {continue;} let q=m[k][c].div_euclid(p); for &z in &cols { if pr[z]!=0 { m[k][z]=m[k][z].checked_sub(q.checked_mul(pr[z])?)?; } } if m[k][c]!=0 {clean=false;} }
    if !clean {continue;}
    // columns
    let mut cl2=true; for &z in &cols { if z!=c && m[ri][z]!=0 { let q=m[ri][z].div_euclid(p); m[ri][z]-=q*p; if m[ri][z]!=0 {cl2=false;} } }
    if !cl2 {continue;}
    if pv>1 { if let Some(k)=(0..m.len()).find(|&k|k!=ri&&cols.iter().any(|&z|m[k][z]%pv!=0)) { let o=m[k].clone(); for &z in &cols {m[ri][z]=m[ri][z].checked_add(o[z])?;} continue; } }
    fac.push(pv); m.remove(ri); cols.retain(|&z|z!=c); }
  let z=cols.len(); fac.sort(); for _ in 0..z-1 {fac.push(0);} Some(fac) }
pub fn v(p:i128,mut a:i128)->i64{ if a==0 {return 1000;} let mut k=0; while a%p==0 {a/=p;k+=1;} k }
pub fn dp(h:&[i128],p:i128)->i64{ h.iter().filter(|x|**x%p==0).count() as i64 }
pub fn fd(d:i64)->i64{ d.min((d+1)/2+2) }
pub fn e3(d:i64,j:i64)->i64{ if j==0 {d} else if j<fd(d) {(d-2*j+1).max(1)} else {0} }
