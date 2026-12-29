// Tests of the theorems A, A', B, C in R5-stronger-results-proofs.md. Every link is computed directly as one closed braid.
// Coefficients are residues modulo Q = 3^12 5^6 7^5 11^4; valuations are exact below the caps CAP. "INF" means: 0 at the cap.
include!("R2_lib.rs");
const Q:i128=531441*15625*16807*14641; const PR:[(i128,i64);4]=[(3,12),(5,6),(7,5),(11,4)];
fn red(f:&mut P){ for a in f.iter_mut() { *a=a.rem_euclid(Q); } }
type St=Vec<Option<P>>;
fn start(tl:&TL,len:usize)->St{ let mut v:St=vec![None;tl.d.len()]; let mut o=vec![0i128;len]; o[0]=1; v[0]=Some(o); v }
fn run(tl:&TL,mut v:St,w:&[i32],len:usize)->St{ let nd=tl.d.len();
  for &a in w { let i=a.unsigned_abs() as usize; let inv=a<0; let mut u:Vec<Option<P>>=vec![None;nd];
    let mut add=|j:usize,f:&P,sg:i128| match &mut u[j]{ Some(g)=>for a in 0..len {g[a]+=sg*f[a];}, None=>u[j]=Some(f.iter().map(|z|sg*z).collect()) };
    for k in 0..nd { if let Some(f)=&v[k] { if inv { add(k,&mt(f,true),1) } else { add(k,f,1) } let (j,lp)=tl.act[k][i-1];
      if lp { add(j,&mx(f,true),-1) } else if tl.par[k]==0 { add(j,f,1) } else { add(j,&mt(f,true),1) } } }
    for f in u.iter_mut().flatten() { red(f); } v=u; }
  v }
fn trace(tl:&TL,v:&St,len:usize)->P{ let nd=tl.d.len();
  let mut r=vec![0i128;len]; for k in 0..nd { if let Some(f)=&v[k] { let l=tl.loops[k]; let e=tl.par[k] as usize+tl.n-l; let mut g=f.clone();
      for _ in 0..e/2 {g=mt(&g,true);} for _ in 0..l-1 {g=mx(&g,true);} let sg=if (l-1)%2==1 {-1} else {1}; for a in 0..len {r[a]+=sg*g[a];} } } red(&mut r); r }
fn cs(tl:&TL,w:&[i32],len:usize)->P{ trace(tl,&run(tl,start(tl,len),w,len),len) }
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
// R10: carries out the construction in the proof of Theorem E and checks each claim. Usage: R10_E <seed> <groups> <dmin> <dmax> ring3 ring4 ring5
// Even part: the link of Theorem A' for d'=2*floor(d/2), as one closed braid. The summands T(2,h) come from the series of the closed 2-braid,
// multiplied in; for up to 10 strands the whole connected sum is also computed as one closed braid.
fn mul(a:&P,b:&P)->P{ let n=a.len(); let mut c=vec![0i128;n]; for i in 0..n {for k in 0..n-i { c[i+k]=(c[i+k]+a[i]*b[k])%Q; }} c }
fn tm(a:&P)->P{ (0..a.len()).map(|i|((if i>0 {a[i-1]} else {0})-a[i]).rem_euclid(Q)).collect() }
fn f3(d:usize)->usize{ d.min((d+1)/2+2) }
fn main(){ let a:Vec<String>=std::env::args().collect(); let mut g=Rng(a[1].parse::<u64>().unwrap()*0x9E3779B97F4A7C15|1); let cnt:usize=a[2].parse().unwrap(); let (d0,d1):(usize,usize)=(a[3].parse().unwrap(),a[4].parse().unwrap());
  let rings:Vec<Vec<i32>>=a[5..].iter().map(|f|std::fs::read_to_string(f).unwrap().split(|c:char|!(c.is_ascii_digit()||c=='-')).filter_map(|x|x.parse().ok()).skip(2).collect()).collect();
  let mut tls:HashMap<usize,TL>=HashMap::new(); let mut st:std::collections::BTreeMap<String,usize>=Default::default(); let mut bad=0; let len=12; let vl=|c:i128|val(3,12,c);
  let mut cache:HashMap<usize,St>=HashMap::new();
  for it in 0..cnt { let d=d0+g.r(d1-d0+1); let nu=g.r(3); // nu prime-to-3 summands
    let kind=it%4; let mut h:Vec<i64>=(0..d).map(|_|{ let t=match kind {0=>3,1=>[3,9,27][g.r(3)],2=>[3,3,9,27,81,0][g.r(6)],_=>[3,9,0,0][g.r(4)]}; t*[1,1,2,5,4][g.r(5)] }).collect(); h.sort_by_key(|x|if *x==0 {99} else {v(3,*x as i128)});
    let q:Vec<i64>=(0..nu).map(|_|[2,5,4,7,1][g.r(5)]).collect(); let e:Vec<i64>=h.iter().map(|x|if *x==0 {12} else {v(3,*x as i128)}).collect(); let _=&e;
    let two=|tls:&mut HashMap<usize,TL>,m:i64|->P{ let mut w=vec![]; pw(&mut w,1,m); let t=tls.entry(2).or_insert_with(||TL::new(2)); cs(t,&w,len) };
    // even part: drop one factor 3|h if d is odd
    let odd=d%2==1; let ix=g.r(d.max(1)); let hx=if odd {h[ix]} else {1}; let mut he=h.clone(); if odd {he.remove(ix);} let jp=d/2; let n=2*jp+1; let mut w:Vec<i32>=vec![]; let none=vec![]; let mut last:P=vec![];
    if jp>0 { let t=tls.entry(n).or_insert_with(||TL::new(n)); w=base(jp,0,if jp>=3 {&rings[jp-3]} else {&none}); 
      let mut sv=cache.entry(n).or_insert_with(||run(t,start(t,len),&w,len)).clone(); let mut c=trace(t,&sv,len); if vl(c[jp])!=1 {bad+=1; println!("base {}",jp);} last=c.clone();
      for i in 0..2*jp { if he[i]==0 {continue;} let mut hit=false; for sg in [1,-1] { let mut b=w.clone(); pw(&mut b,i+1,sg*he[i]); let z=run(t,sv.clone(),&b[w.len()..],len); c=trace(t,&z,len); if vl(c[jp])==1 {w=b;sv=z;last=c.clone();hit=true;break;} if he[i]%9==0 {break;} } if !hit {bad+=1; println!("A' step fails {:?}",he); break;} }
      let mut ee:Vec<i64>=he.iter().map(|x|if *x==0 {12} else {v(3,*x as i128)}).collect(); ee.sort(); if exps(n,&w,3,12)!=ee {bad+=1; println!("group");}
      let _=c; }
    let mut s=if jp>0 {last} else {let mut z=vec![0;len]; z[0]=1; z}; for &m in &q { let z=two(&mut tls,m); s=mul(&s,&z); }
    // choices: sign of the last summand
    let cands:Vec<(i64,P)>=if odd { [1,-1].iter().map(|sg|{ let z=two(&mut tls,sg*hx); (*sg,mul(&s,&z)) }).collect() } else {vec![(1,s.clone())]};
    let tot=2*jp+nu+odd as usize+1; if tot<=9 { let (sg,c)=&cands[0]; let mut wf=w.clone(); let mut k=2*jp+1; for &m in &q {pw(&mut wf,k,m);k+=1;} if odd {pw(&mut wf,k,sg*hx);} let t=tls.entry(tot).or_insert_with(||TL::new(tot)); let y=cs(t,&wf,len); let ng:P=y.iter().map(|z|(Q-z)%Q).collect(); if &y!=c&&&ng!=c {bad+=1; println!("connected sum differs");} *st.entry("whole link also computed as one closed braid".into()).or_insert(0)+=1; }
    let f=f3(d); let mut ok=true; let mut say=|x:&str|{ ok=false; println!("FAIL {} d={} h={:?} q={:?}",x,d,h,q); };
    for (_,c) in &cands { // Proposition 8.3 for every j, and 3 does not divide c_f(d)
      for j in 0..f { let lo=if j==0 {d as i64} else {(d as i64-2*j as i64+1).max(1)}; if vl(c[j])<lo {say("lower bound");} }
      if !(d<=5&&jp>0) || true { if d>=6||d==0 { if vl(c[f])!=0 {say("3 | c_f(d)");} } } }
    if d<=5 { let mut z=vec![0i128;len]; z[0]=1; for &m in h.iter().chain(q.iter()) {let y=two(&mut tls,m); z=mul(&z,&y);} if vl(z[d])!=0||(0..d).any(|i|vl(z[i])==0) {say("sum of T(2,h)");} }
    // d/2<j<f(d)
    let mut j=d/2+1; let mut cur:Vec<P>=vec![]; if j<f { if !odd { cur=vec![s.clone()]; if vl(s[j-1])!=1 {say("c_(d/2)");} let y=tm(&s); if vl(s[j]).min(vl(y[j]))!=1 {say("even, j=d/2+1");} if vl(s[j])>1 {*st.entry("even d: second exponent a needed".into()).or_insert(0)+=1;} }
        else { let o:Vec<&P>=cands.iter().map(|x|&x.1).filter(|c|vl(c[j])==1).collect(); if o.is_empty() {say("odd, j=(d+1)/2");} else {cur=vec![o[0].clone()]; if o.len()==1 {*st.entry("odd d: only one sign works".into()).or_insert(0)+=1;}} }
        *st.entry(format!("d={} j={} value 1",d,j)).or_insert(0)+=1; j+=1; }
    if j<f&&!cur.is_empty() { let c=&cur[0]; let y=tm(c); if (0..j-1).any(|i|vl(c[i])<2)||vl(c[j]).min(vl(y[j]))!=1 {say("odd, j=(d+3)/2");} *st.entry(format!("d={} j={} value 1",d,j)).or_insert(0)+=1; if j+1!=f {say("range");} }
    if d>=6 { let mut c=cands[0].1.clone(); let mut un=vec![false;len]; for _ in 0..len { for i in f..len {un[i]|=vl(c[i])==0;} c=tm(&c); } if (f..len).any(|i|!un[i]) {say("j>=f(d)");} *st.entry(format!("d={} all j from f(d)={} to 11 value 0",d,f)).or_insert(0)+=1; }
    if !ok {bad+=1;} *st.entry(format!("d={} groups",d)).or_insert(0)+=1; }
  for (k,x) in &st {println!("{}: {}",k,x);} println!("failures {}",bad); }
