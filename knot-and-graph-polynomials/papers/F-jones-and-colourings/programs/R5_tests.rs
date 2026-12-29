// Tests of the theorems A, A', B, C in R5-stronger-results-proofs.md. Every link is computed directly as one closed braid.
// Coefficients are residues modulo Q = 3^12 5^6 7^5 11^4; valuations are exact below the caps CAP. "INF" means: 0 at the cap.
include!("R2_lib.rs");
const Q:i128=531441*15625*16807*14641; const PR:[(i128,i64);4]=[(3,12),(5,6),(7,5),(11,4)];
fn red(f:&mut P){ for a in f.iter_mut() { *a=a.rem_euclid(Q); } }
// coefficients c_0..c_{len-1} of V in x=t+1, modulo Q, up to a unit
fn cs(tl:&TL,w:&[i32],len:usize)->P{ let nd=tl.d.len(); let mut v:Vec<Option<P>>=vec![None;nd]; let mut o=vec![0i128;len]; o[0]=1; v[0]=Some(o);
  for &a in w { let i=a.unsigned_abs() as usize; let inv=a<0; let mut u:Vec<Option<P>>=vec![None;nd];
    let mut add=|j:usize,f:&P,sg:i128| match &mut u[j]{ Some(g)=>for a in 0..len {g[a]+=sg*f[a];}, None=>u[j]=Some(f.iter().map(|z|sg*z).collect()) };
    for k in 0..nd { if let Some(f)=&v[k] { if inv { add(k,&mt(f,true),1) } else { add(k,f,1) } let (j,lp)=tl.act[k][i-1];
      if lp { add(j,&mx(f,true),-1) } else if tl.par[k]==0 { add(j,f,1) } else { add(j,&mt(f,true),1) } } }
    for f in u.iter_mut().flatten() { red(f); } v=u; }
  let mut r=vec![0i128;len]; for k in 0..nd { if let Some(f)=&v[k] { let l=tl.loops[k]; let e=tl.par[k] as usize+tl.n-l; let mut g=f.clone();
      for _ in 0..e/2 {g=mt(&g,true);} for _ in 0..l-1 {g=mx(&g,true);} let sg=if (l-1)%2==1 {-1} else {1}; for a in 0..len {r[a]+=sg*g[a];} } } red(&mut r); r }
fn val(p:i128,cap:i64,a:i128)->i64{ let mut k=0; let mut a=a.rem_euclid(Q); while k<cap && a%p==0 {a/=p;k+=1; if a==0 {return cap;}} k }
fn inv(a:i128,m:i128)->i128{ let (mut r0,mut r1,mut s0,mut s1)=(a.rem_euclid(m),m,1i128,0i128); while r1!=0 {let q=r0/r1; let t=r0-q*r1;r0=r1;r1=t; let t=s0-q*s1;s0=s1;s1=t;} s0.rem_euclid(m) }
// exponents of p in the n-1 invariant factors, from the colours of the n strands (matrix 1-B without row and column 1)
fn exps(n:usize,w:&[i32],p:i128,cap:i64)->Vec<i64>{ let m=p.pow(cap as u32); let mut c:Vec<Vec<i128>>=(0..n).map(|i|(0..n).map(|j|(i==j) as i128).collect()).collect();
  for &a in w { let i=a.unsigned_abs() as usize-1; let (x,y)=(c[i].clone(),c[i+1].clone()); if a>0 { c[i]=(0..n).map(|k|(2*x[k]-y[k]).rem_euclid(m)).collect(); c[i+1]=x; } else { c[i]=y.clone(); c[i+1]=(0..n).map(|k|(2*y[k]-x[k]).rem_euclid(m)).collect(); } }
  let r=n-1; let mut a:Vec<Vec<i128>>=(1..n).map(|i|(1..n).map(|j|(((i==j) as i128)-c[i][j]).rem_euclid(m)).collect()).collect(); let mut out=vec![]; let vl=|z:i128|->i64{ if z==0 {cap} else {v(p,z)} };
  for s in 0..r { let mut b=(cap+1,0,0); for i in s..r {for j in s..r { let k=vl(a[i][j]); if k<b.0 {b=(k,i,j);} }} a.swap(s,b.1); for row in a.iter_mut() {row.swap(s,b.2);} out.push(b.0); if b.0==cap {continue;}
    let pk=p.pow(b.0 as u32); let iu=inv(a[s][s]/pk,m); let piv=a[s].clone(); for i in s+1..r { let f=(a[i][s]/pk)*iu%m; for j in s..r { a[i][j]=(a[i][j]-f*piv[j]).rem_euclid(m); } } } out.sort(); out }
fn pw(w:&mut Vec<i32>,i:usize,m:i64){ for _ in 0..m.abs() { w.push(if m>0 {i as i32} else {-(i as i32)}); } }
fn base(j:usize,off:usize,ring:&Vec<i32>)->Vec<i32>{ let mut w=vec![]; match j { 1=>for _ in 0..6 {w.extend([1,2]);}, 2=>for _ in 0..10 {w.extend([1,2,3,4]);}, _=>w=ring.clone() }; w.iter().map(|x|x+x.signum()*off as i32).collect() }
fn main(){ let arg:Vec<String>=std::env::args().collect(); let mode=&arg[1]; let mut g=Rng(arg[2].parse::<u64>().unwrap()*0x9E3779B97F4A7C15|1); let cnt:usize=arg[3].parse().unwrap();
  let ring:Vec<i32>=if arg.len()>4 { std::fs::read_to_string(&arg[4]).unwrap().split(|c:char|!(c.is_ascii_digit()||c=='-')).filter_map(|x|x.parse().ok()).skip(2).collect() } else {vec![]};
  let tls:Vec<TL>=(0..10).map(|n|TL::new(n.max(1))).collect(); let mut st:std::collections::BTreeMap<String,usize>=Default::default(); let mut fails=0;
  if mode=="A" { for _ in 0..cnt { let n=[3,5,7,7,5,9][g.r(6)]; let mut w:Vec<i32>=vec![]; let np=2+g.r(if n==9 {5} else {9}); let mut add=|w:&mut Vec<i32>,g:&mut Rng|{ let k=g.r(7); let h:Vec<i32>=(0..k).map(|_|{let i=1+g.r(n-1) as i32; if g.r(2)==0 {i} else {-i}}).collect(); let mut m:Vec<i32>=vec![];
        match g.r(10) { 0..=5=>{ let e=[3,3,9,9,27,27,81][g.r(7)]; pw(&mut m,1+g.r(n-1),if g.r(2)==0 {e} else {-e}); }, 6|7 if n>=5=>{ m=base(2,g.r(n-4),&ring); if g.r(2)==0 {m=m.iter().rev().map(|x|-x).collect();} }, 8=>{ m=base(1,g.r(n-2),&ring); if g.r(2)==0 {m=m.iter().rev().map(|x|-x).collect();} }, _=>{ pw(&mut m,1+g.r(n-1),[1,2,-1,-2,5,4][g.r(6)]); } }
        w.extend(&h); w.extend(&m); w.extend(h.iter().rev().map(|x|-x)); };
      for _ in 0..np { add(&mut w,&mut g); }
      let e=exps(n,&w,3,12); let d=e.iter().filter(|x|**x>0).count(); if d<2 {continue;} let c=cs(&tls[n],&w,d/2+1);
      if d>=4&&e.iter().filter(|x|**x>=2).count()>=3 {*st.entry("links with d_3>=4 and at least three invariant factors divisible by 9".into()).or_insert(0)+=1;}
      for j in 1..=d/2 { let b:i64=1+e[..n-1-2*j].iter().sum::<i64>(); let vj=val(3,12,c[j]); if vj<b.min(12) {fails+=1; println!("FAIL A {:?} {:?} j={}",w,e,j);}
        if b<12 { let s=b>(d as i64-2*j as i64+1); *st.entry(format!("A: d={} j={} bound {} attained {}",d,j,if s {"> d-2j+1"} else {"= d-2j+1"},vj==b)).or_insert(0)+=1; } } } }
  if mode=="S" { // Theorems A' and B for random groups: invariant factors h_1|...|h_r with r<=8
    for _ in 0..cnt { let r=2+g.r(7); let j=1+g.r((r/2).min(if ring.is_empty() {2} else {3})); if ring.len()>0&&j!=3 {continue;} let s=r-2*j;
      let mut h:Vec<i64>=vec![]; let mut x=1i64; for i in 0..r { let f=[1,1,2,3,3,5,7,11,9,0][g.r(10)]; if x*f>400 {h.push(x);} else {x*=f; h.push(x);} let _=i; }
      if g.r(4)==0 { let q=[3,3,3,5,7,11][g.r(6)]; for z in h.iter_mut() {*z=q;} }
      let ex=|p:i128|->Vec<i64>{ h.iter().map(|z|if *z==0 {PR.iter().find(|a|a.0==p).unwrap().1} else {v(p,*z as i128)}).collect() };
      // B: j blocks F(m,m') and T(2,h_i), all as one braid on r+1 strands
      { let mut w=vec![]; for i in 0..j { w.extend(base(1,2*i,&ring)); pw(&mut w,2*i+1,h[s+2*i]); pw(&mut w,2*i+2,h[s+2*i+1]); } for i in 0..s { pw(&mut w,2*j+1+i,if g.r(2)==0 {h[i]} else {-h[i]}); }
        let c=cs(&tls[r+1],&w,j+1); for &(p,cap) in &PR { let e=ex(p); let mut q=e.clone(); q.sort(); if exps(r+1,&w,p,cap)!=q {fails+=1; println!("FAIL group {:?} p={}",h,p);} if p==3||e[s]==0 {continue;} let b:i64=e[..s].iter().sum(); let vj=val(p,cap,c[j]); if vj!=b.min(cap) {fails+=1; println!("FAIL B {:?} j={} p={} {} {}",h,j,p,b,vj);} *st.entry(format!("B: p={} d={} j={} {}",p,e.iter().filter(|x|**x>0).count(),j,if b>=cap {"cap/INF"} else if s>0&&e[0]!=e[s-1] {"finite, mixed exponents"} else {"finite, equal exponents"})).or_insert(0)+=1; } }
      // A': base braid with first coefficient of valuation 1, then sigma_i^(+-h); signs chosen as in the proof
      let e=ex(3); if e[s]==0 {continue;} let b:i64=1+e[..s].iter().sum::<i64>(); let mut w=base(j,0,&ring); if val(3,12,cs(&tls[2*j+1],&w,j+1)[j])!=1 {fails+=1; println!("FAIL base");}
      for i in 0..2*j { let m=h[s+i]; let mut a=w.clone(); pw(&mut a,i+1,m); if m%9!=0 && val(3,12,cs(&tls[2*j+1],&a,j+1)[j])!=1 { a=w.clone(); pw(&mut a,i+1,-m); *st.entry("A': sign changed in the first factor".into()).or_insert(0)+=1; } w=a; if val(3,12,cs(&tls[2*j+1],&w,j+1)[j])!=1 {fails+=1; println!("FAIL A' step {:?} j={}",h,j);} }
      let w0=w.clone(); for i in 0..s { pw(&mut w,2*j+1+i,h[i]); } let mut c=cs(&tls[r+1],&w,j+1); let exc=j==1&&s>0&&e[s-1]==1&&e[s]==1&&e[s+1]==1;
      if b<12&&val(3,12,c[j])!=b { if !exc {fails+=1; println!("FAIL A' not exceptional {:?} j={}",h,j);} w=w0; for i in 0..s { pw(&mut w,2*j+1+i,if i==s-1 {-h[i]} else {h[i]}); } c=cs(&tls[r+1],&w,j+1); *st.entry("A': sign changed in the exceptional case".into()).or_insert(0)+=1; }
      let mut q=e.clone(); q.sort(); if exps(r+1,&w,3,12)!=q {fails+=1; println!("FAIL A' group");}
      let vj=val(3,12,c[j]); if vj!=b.min(12) {fails+=1; println!("FAIL A' {:?} j={} {} {}",h,j,b,vj);} *st.entry(format!("A': d={} j={} {}",e.iter().filter(|x|**x>0).count(),j,if b>=12 {"cap/INF"} else if s>0&&e[0]!=e[s-1] {"finite, mixed exponents"} else {"finite, equal exponents"})).or_insert(0)+=1; } }
  if mode=="C" { for (k,mm) in [(1,5),(2,6),(3,4),(4,2)] { for m in 1..=mm { let n=2*k; let mut w=vec![]; for _ in 0..n*m {w.extend(1..n as i32);} let c=cs(&tls[n],&w,k+1); let mut z=1i128; for a in k+1..=2*k {z*=a as i128;} for _ in 0..m {} z*=(m as i128).pow(k as u32); let ok=(0..k-1).all(|a|c[a]==0)&&(c[k-1]==z%Q||c[k-1]==(-z).rem_euclid(Q)); if !ok {fails+=1;} println!("T({},{}): first coefficient {} = +-m^k(2k)!/k! and earlier ones 0: {}",n,n*m,z,ok); } } }
  for (k,x) in &st {println!("{}: {}",k,x);} println!("failures {}",fails); }
