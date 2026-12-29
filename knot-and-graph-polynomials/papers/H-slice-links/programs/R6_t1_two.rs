// Two components: claims A1 and A3, and the classical values at i and omega.
// usage: R6_t1_two <seed> <family 1..4> <number of trials>
include!("R6_core.rs");
use std::collections::{BTreeMap,HashSet};
fn rand_open(g:&mut Rng,nx:usize,mw:usize,pos:f64)->Vec<Ev>{ // random diagram with 4 open ends at the top
 let mut r=vec![Cup(0)];let mut w=2;let mut k=0;
 while k<nx{let z=g.below(100);if w<mw&&(z<18||w==0){r.push(Cup(g.below(w+1)));w+=2;}else if w>2&&z<34{r.push(Cap(g.below(w-1)));w-=2;}else if w>=2{let i=g.below(w-1);for _ in 0..1+g.below(2){r.push(X(i,if g.p(pos){1}else{-1}));k+=1;}}}
 while w>4{r.push(Cap(g.below(w-1)));w-=2;} while w<4{r.push(Cup(g.below(w+1)));w+=2;} r}
struct St{n:usize,a1:usize,a3n:usize,bad:usize,wide:HashSet<Vec<i64>>,lks:BTreeMap<i32,usize>,a3s:BTreeMap<i64,usize>,qpar:[usize;2],nz:usize,diff:BTreeMap<(i32,i64),usize>,cl:[usize;4],s1:usize}
fn check(d:&[Ev],fl:u32,s:&mut St){
 let f=info(d,fl);assert!(f.nc==2&&width_ok(d));let l=lk(&f,0,1) as i64;let nn=n_poly(d,&f);
 // classical values, for every link: N=-sV. N(i)=0 if lk odd, else +-(1+i); N(omega)=1+omega
 let vi=nn.at_i();let prop=l%2==0;assert!(if prop{vi==(1,1)||vi==(-1,-1)}else{vi==(0,0)},"V(i) {:?} {:?}",vi,d);assert!(nn.at_w()==(1,1));s.cl[prop as usize]+=1;
 let k:Vec<Vec<Ev>>=(0..2).map(|c|sub(d,&f,1<<c)).collect();let kf:Vec<Info>=k.iter().map(|x|info(x,0)).collect();
 let v:Vec<Poly>=(0..2).map(|c|w_poly(&k[c],&kf[c]).unwrap()).collect();let a:Vec<i64>=(0..2).map(|c|a2(&kf[c].code[0],&kf[c].sign)).collect();
 for c in 0..2{assert!(v[c].u(2)==-3*a[c] as i128&&v[c].at_i()==(if a[c]%2==0{1}else{-1},0)&&v[c].at_w()==(1,0));assert!(a2(&f.code[c],&f.sign)==a[c]);}
 let v12=v[0].mul(&v[1]);let a3=a3(&f);let lam=a3-l*(a[0]+a[1]);
 // step 1 of A3: 16 D_k for the power series D, every link
 let nk:Vec<i128>=(0..4).map(|j|nn.u(j)).collect();let p2=v12.u(2);let p3=v12.u(3);let li=l as i128;
 let w16=[8*nk[0],8*nk[1]-4*nk[0],8*nk[2]-4*nk[1]+2*nk[0],8*nk[3]-4*nk[2]+2*nk[1]-nk[0]];
 let c=[16,24*li,18*li*li-12*li,9*li*li*li-18*li*li+8*li];
 assert!(w16[0]==c[0]&&w16[1]==c[1]);assert!(w16[2]-c[2]-16*p2==6*li*li);
 assert!(w16[3]-c[3]-c[1]*p2-16*p3==24*lam as i128+2*li-6*li*li+7*li*li*li,"D3");s.s1+=1;
 // sign at i for lk 0: W(i)=V1V2(i)*(-1)^a3
 if l==0{let e=v12.at_i().0*if a3%2==0{1}else{-1};assert!(vi==(e,e),"Arf");s.cl[2]+=1;if a3%2!=0{s.cl[3]+=1;}}
 let one=p(&[1,1]);let w=match nn.div(&one){Some(w)=>w,None=>{assert!(nn.at_pm1(-1)!=0);return;}};
 // here V(-1)=0
 s.n+=1; if l%4!=0{s.bad+=1;println!("COUNTEREXAMPLE 4|lk {:?}",d);return;}
 *s.lks.entry(l as i32).or_insert(0)+=1;let k=l/4;
 let mut key=w.c.clone();key.push(w.lo as i64);key.push(a3);key.push(l);key.push(v12.at_pm1(-1));s.wide.insert(key);
 let dd=w.add(&v12.mul(&Poly::mono(1,(6*k) as i32)),-1);
 let base=p(&[1,1,1]).mul(&p(&[1,0,1]));let um=p(&[-1,1]);
 let df=w.at_pm1(-1)-v12.at_pm1(-1);
 if l==0{ let q=dd.div(&base.mul(&um.pow(3)));match q{None=>{s.bad+=1;println!("A1 DIVISION FAILS {:?}",d)}Some(q)=>{let (q1,qm)=(q.at_pm1(1),q.at_pm1(-1));
   if 4*q1!=a3||df != -16*qm||(q1-qm)%2!=0||(df-4*a3)%32!=0{s.bad+=1;println!("A1 FAILS {:?}",d);} s.a1+=1;if !dd.is_zero(){s.nz+=1;}*s.a3s.entry(a3).or_insert(0)+=1;s.qpar[(q1&1) as usize]+=1;}}}
 else{ let q=dd.div(&base.mul(&um.pow(2)));match q{None=>{s.bad+=1;println!("A3 DIVISION FAILS {:?}",d)}Some(q)=>{
   if q.at_pm1(1)!=k*k||(lam-k)%4!=0||(df-(4*lam+8*k*k-4*k)).rem_euclid(32)!=0||(q.u(1)-((lam-k)/4) as i128)%2!=0{s.bad+=1;println!("A3 FAILS {:?}",d);} s.a3n+=1;*s.diff.entry((l as i32,df.rem_euclid(32))).or_insert(0)+=1;}}}
}
// At delta=0 the crossings 0 and 1 act on x*(01)(23)+y*(03)(12) by integers: with y=A^-2*y', X(0) gives x-=y' and X(1) gives y'+=x (up to units).
// The closing caps read off y'. So the rational tangle that makes the determinant 0 is found with the Euclidean algorithm.
fn complete(g:&mut Rng,st:&HashMap<M,u64>,r8:(u64,u64),mx:i64)->Option<Vec<Ev>>{
 let x=*st.get(&vec![1u8,0,3,2]).unwrap_or(&0);let y=*st.get(&vec![3u8,2,1,0]).unwrap_or(&0);let y=mm(y,mm(r8.0,r8.0));
 let (mut a,mut b):(i64,i64); if y==0{return Some(vec![Cap(0),Cap(0)]);}
 let q=mm(x,pw(y,PR-2)); // x/y' mod PR, reconstruct as a fraction
 let (mut r0,mut r1,mut t0,mut t1)=(PR as i128,q as i128,0i128,1i128);while r1>1_000_000_000{let k=r0/r1;let r2=r0-k*r1;r0=r1;r1=r2;let t2=t0-k*t1;t0=t1;t1=t2;}
 if r1.abs()>100000||t1.abs()>100000{return None;} a=r1 as i64;b=t1 as i64;
 let mut c=vec![];let mut tot=0;
 while b!=0{ if a==0{ c.push(X(0,-1));a+=b;tot+=1;continue;}
  if a.abs()>b.abs()||(a.abs()==b.abs()&&false){let k=a/b;let k=if a%b==0||g.p(0.3){k-(a.signum()*b.signum())}else{k};let k=if k==0{a.signum()*b.signum()}else{k};a-=k*b;tot+=k.abs();for _ in 0..k.abs(){c.push(X(0,k.signum() as i32));}}
  else{let k=b/a;b-=k*a;tot+=k.abs();for _ in 0..k.abs(){c.push(X(1,-k.signum() as i32));}}
  if tot>mx{return None;}}
 c.push(Cap(0));c.push(Cap(0));Some(c)}
fn main(){let a:Vec<u64>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect();let mut g=Rng(a[0]*1000003+a[1]);let r8=root8();
 let mut s=St{n:0,a1:0,a3n:0,bad:0,wide:HashSet::new(),lks:BTreeMap::new(),a3s:BTreeMap::new(),qpar:[0;2],nz:0,diff:BTreeMap::new(),cl:[0;4],s1:0};
 for t in 0..a[2]{ let pos=if g.p(0.5){0.5}else{0.85};
  match a[1]{
  1=>{ // random closed braids
   let n=3+g.below(3);let m=n+3+g.below(14);let w:Vec<Ev>=(0..m).map(|_|X(g.below(n-1),if g.p(pos){1}else{-1})).collect();let d=closure(n,&w);
   if info(&d,0).nc==2&&(t%50==0||det_zero(&d,r8)){check(&d,g.below(4) as u32,&mut s);}}
  2=>{ // random 2-tangle, completed by a rational tangle such that the determinant is 0
   // (plat-like: 6 or 8 strands, a random braid, all but 4 strands capped)
   let w=if g.p(0.7){6}else{8};let mut r:Vec<Ev>=(0..w/2).map(|_|Cup(0)).collect();for j in 0..w/2{r[j]=Cup(2*j);}let nx=9+g.below(18);for _ in 0..nx{r.push(X(g.below(w-1),if g.p(pos){1}else{-1}));}let mut q=w;while q>4{r.push(Cap(g.below(q-1)));q-=2;}let mut m=HashMap::new();m.insert(vec![],1u64);let st=mstate(&r,m,r8,false);
   if let Some(c)=complete(&mut g,&st,r8,40){let mut d=r.clone();d.extend(c);assert!(det_zero(&d,r8));if info(&d,0).nc==2{check(&d,g.below(4) as u32,&mut s);}}}
  3=>{ // a random closed braid with determinant 0, infected by a random 2-bridge knot along 1, 2 or 3 strands
   let n=3+g.below(2);let m=n+3+g.below(12);let w:Vec<Ev>=(0..m).map(|_|X(g.below(n-1),if g.p(pos){1}else{-1})).collect();let d=closure(n,&w);
   if info(&d,0).nc==2&&det_zero(&d,r8){ if let Some(k)=long2b(&mut g,3){let h=1+g.below(3);let q=g.below(2*n-h+1);let cut=n+g.below(m+1);let mut e=d[..cut].to_vec();e.extend(shift(&par0(&k,h),q));e.extend_from_slice(&d[cut..]);
     if e.len()<110&&det_zero(&e,r8){check(&e,g.below(4) as u32,&mut s);}}}}
  _=>{ // twisted 2-tangles with long twist regions and a rational completion, large linking numbers
   let mut r=vec![Cup(0),Cup(2)];for z in 0..2+g.below(3){ let q=if z>0&&g.p(0.25){g.below(3)}else{1};
     r.push(Cup(q+2));let sg=if g.p(0.5){1}else{-1};for h in 0..2+g.below(3){let e=g.range(1,4);for _ in 0..e{r.push(X(q+(1-h%2),if h%2==0{sg}else{-sg}));}}r.push(Cap(q+2-g.below(2)*2));}
   let mut m=HashMap::new();m.insert(vec![],1u64);let st=mstate(&r,m,r8,false);
   if let Some(c)=complete(&mut g,&st,r8,40){let mut d=r.clone();d.extend(c);assert!(det_zero(&d,r8));if d.len()<100&&info(&d,0).nc==2{check(&d,g.below(4) as u32,&mut s);}}}
  }}
 println!("seed {} family {} trials {}: links with V(-1)=0: {}, distinct (W,a3,lk,v): {}, failures {}",a[0],a[1],a[2],s.n,s.wide.len(),s.bad);
 println!(" A1 tested {} (W != v for {}), Q(1) even/odd {:?}, a3 values {:?}",s.a1,s.nz,s.qpar,s.a3s);
 println!(" A3 tested {}, linking numbers {:?}\n differences mod 32 {:?}",s.a3n,s.lks,s.diff);
 println!(" value at i and omega, all links: improper {}, proper {}; lk=0: {} of which a3 odd {}; step 1 of A3 on {} links",s.cl[0],s.cl[1],s.cl[2],s.cl[3],s.s1);
}
