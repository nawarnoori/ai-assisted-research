include!("M5_core.rs");
// Lemma A and steps (2),(3),(4),(5),(7),(8) on random string links with 2 strands, given as slices on 2 open strands.
fn sl(g:&mut Rng)->Vec<Op>{let n=2+g.r(4);let mut w:Vec<Op>=(2..n).map(|i|Cup(i)).collect();let k=4+g.r(16);for _ in 0..k{w.push(X(g.r(n-1),g.b()));}for i in (2..n).rev(){w.push(Cap(i));}w}
fn close(w:&[Op])->Vec<Op>{let mut r=vec![Cup(0),Cup(1)];r.extend_from_slice(w);r.push(Cap(1));r.push(Cap(0));r}
fn plat(w:&[Op])->Vec<Op>{let mut r=vec![Cup(0)];r.extend_from_slice(w);r.push(Cap(0));r}
fn tr(w:&[Op])->Option<Tr>{let c=close(w);let t=trace(&c,&[]);if t.nc!=2{return None}
 // strand i must return to position i and not wander: component of bottom i is i
 if t.comp[2]==t.comp[6]{return None}let t=trace(&c,&[3,7]);if t.lk2!=0{return None}Some(t)}
fn lie(p:&M,n:usize)->bool{ // Dynkin: p Lie iff D(p)=n p
 let mut s=[0i128;NM];for x in 0..1usize<<n{let v=p[(1<<n)+x];if v==0{continue}let b=|i:usize|(x>>(n-1-i))&1;let mut e=[0i128;NM];e[2+b(0)]=1;
  for i in 1..n{let mut f=[0i128;NM];for y in 0..1usize<<i{let u=e[(1<<i)+y];if u!=0{f[(1<<(i+1))+2*y+b(i)]+=u;f[(1<<(i+1))+(b(i)<<i)+y]-=u;}}e=f;}
  for j in 0..NM{s[j]+=v*e[j];}}
 (0..1usize<<n).all(|x|s[(1<<n)+x]==n as i128*p[(1<<n)+x])}
fn brk(a:&M,b:&M,n:usize)->Vec<i128>{let mut r=vec![0;1<<(n+1)];for x in 0..1<<n{let(u,v)=(a[(1<<n)+x],b[(1<<n)+x]);
 r[x]+=u;r[2*x]-=u;r[(1<<n)+x]+=v;r[2*x+1]-=v;}r} // [X1,a]+[X2,b]
// coefficients in u=t-1 up to u^5 of a polynomial in t (exponent of A = -4*exponent of t)
fn ser(p:&P)->[i128;6]{let mut r=[0i128;6];for(i,x)in p.c.iter().enumerate(){let e=p.lo+i as i32;if *x==0{continue}assert!(e.rem_euclid(4)==0);let k=(-e/4) as i128;let mut b=1i128;for j in 0..6{r[j]+=x*b;b=b*(k-j as i128)/(j as i128+1);}}r}
fn pm(a:&P,b:&P)->P{let mut r=P{lo:0,c:vec![]};for(i,x)in b.c.iter().enumerate(){if *x!=0{r.add(a,b.lo+i as i32,*x)}}r.trim()}
struct D{w:Vec<Op>,l:[M;2],m:i128,v:P,k1:P,k2:P,pl:P}
fn data(w:Vec<Op>,t:&Tr)->D{let c=close(&w);let l=longs(t);D{m:sm(&l[1],"112"),l,v:jones(&c),k1:jones(&keep(&c,t,0)),k2:jones(&keep(&c,t,1)),pl:jones(&plat(&w)),w}}
fn main(){let a:Vec<String>=std::env::args().collect();let n:usize=a[1].parse().unwrap();let mut g=Rng(a[2].parse().unwrap());
 let mut om:Option<[M;2]>=None;let mut c:BTreeMap<&str,u64>=BTreeMap::new();let mut all:Vec<D>=vec![];let mut mz:Vec<D>=vec![];
 let _=(HashSet::<u8>::new(),std::io::stdout().flush());
 while all.len()<n{let w=sl(&mut g);let Some(t)=tr(&w)else{continue};let d=data(w,&t);if d.m==1&&om.is_none(){om=Some(d.l);println!("omega: {}",show(&d.w));}
  // make non-zero values more frequent
  if d.m==0&&g.r(3)>0{continue}all.push(d);}
 let om=om.unwrap();let mut hm:BTreeMap<i128,u64>=BTreeMap::new();
 let mut inc=|k:&'static str|{*c.entry(k).or_insert(0)+=1;};
 for d in &all{*hm.entry(d.m).or_insert(0)+=1;
  // product relation: l1^-1 x1 l1 l2^-1 x2 l2 = x1 x2 up to degree 5 (either order of the factors)
  let y=|i:usize|mul(&mul(&inv(&d.l[i]),&gen(i)),&d.l[i]);let ok=mul(&y(0),&y(1))==mul(&gen(0),&gen(1))||mul(&y(1),&y(0))==mul(&gen(1),&gen(0));if ok{inc("product relation ok")}else{inc("PRODUCT RELATION FAILS")}
  let mut p=[[0i128;NM];2];for i in 0..2{for j in 0..NM{p[i][j]=d.l[i][j]-d.m*om[i][j];}}
  let low=(0..2).all(|i|(2..32).all(|j|p[i][j]==0));if low{inc("A(i) degrees 1-4 ok")}else{inc("A(i) FAILS")}
  let k=brk(&p[0],&p[1],5).iter().all(|x|*x==0);if k&&lie(&p[0],5)&&lie(&p[1],5){inc("A(ii) (P,Q) in D_5 ok")}else{inc("A(ii) FAILS")}
  if (32..64).any(|j|p[0][j]!=0||p[1][j]!=0){inc("(P,Q) not 0")}
  if d.m!=0&&(!lie(&d.l[0],5)||!lie(&d.l[0],4)){inc("m!=0 and degree 4 or 5 of l_1 not a Lie element")}
  let s=|k:usize|(0..1usize<<k).map(|x|d.l[0][(1<<(k+1))+2*x+1]).sum::<i128>();
  let(e1,e2)=(sm(&d.l[1],"21111"),sm(&d.l[0],"12222"));
  if d.m%4==0{if (s(4)-e1-e2).rem_euclid(2)==0{inc("(5) ok")}else{inc("(5) FAILS")}if (e1+e2).rem_euclid(2)==1{inc("4|m and eps1+eps2 odd")}}
  if s(2).abs()!=d.m.abs()||(d.m!=0&&s(3)%d.m!=0){inc("(4) FAILS")}else{inc("(4) S_2, S_3 ok")}
  // (2),(3): D = -s V - (1+t) V1 V2 ; s = A^-2
  let mut dd=P{lo:0,c:vec![]};dd.add(&d.v,-2,-1);let kk=pm(&d.k1,&d.k2);dd.add(&kk,0,-1);dd.add(&kk,-4,-1);let sr=ser(&dd);
  let a2=|p:&P|{let s=ser(p);assert!(s[1]==0&&s[2]%3==0);-s[2]/3};let(p2,q)=(a2(&d.pl),a2(&d.k1)+a2(&d.k2));
  if sr[0]==0&&sr[1]==0&&sr[2]==0&&sr[3].abs()==3*d.m.abs(){inc("(2) ok")}else{inc("(2) FAILS")}
  if (p2-q-d.m).rem_euclid(2)==0{inc("(3) ok")}else{inc("(3) FAILS")}
  if let Some(w)=d.v.divd(){let x=w.at_minus1()-kk.at_minus1();if sr[4]%2==0&&(x+8*sr[4]).rem_euclid(32)==0{inc("(7) ok, V(-1)=0")}else{inc("(7) FAILS")}
   if (w.at_minus1()-d.pl.at_minus1()).rem_euclid(8)==0{inc("b'(-1)=0 mod 8 ok")}else{inc("b' FAILS")}}}
 // additivity and (8)
 for d in all.into_iter(){if d.v.divd().is_some(){mz.push(d)}else if mz.len()<0{}}
 // add the string links of step (11) so that pairs with m!=0 occur
 for mir in [true,false]{for sh in 0..2{let b=[1,-3,-2,3,1,-2,-3,1,2,2];// strands 1,2 open (sh=0); conjugated by a rotation of the braid picture for sh=1 is covered by M5_unit
   let mut w=vec![Cup(2),Cup(3)];for x in b{let x:i32=if sh==0{x}else{(if x>0{4-x}else{-4-x}) as i32};w.push(X(x.unsigned_abs() as usize-1,(x>0)==mir));}w.push(Cap(3));w.push(Cap(2));
   if let Some(t)=tr(&w){let d=data(w,&t);println!("rho: mirror {} flipped {}: m {} eps {} {} V(-1)=0 {}",mir,sh,d.m,sm(&d.l[1],"21111"),sm(&d.l[0],"12222"),d.v.divd().is_some());for _ in 0..40{let w=d.w.clone();let t=tr(&w).unwrap();mz.push(data(w,&t));}}}}
 let np:usize=a[3].parse().unwrap();for _ in 0..np{let i=if g.b(){mz.len()-1-g.r(160.min(mz.len()))}else{g.r(mz.len())};let j=if g.b(){mz.len()-1-g.r(160.min(mz.len()))}else{g.r(mz.len())};let(x,y)=(&mz[i],&mz[j]);
  let mut w=x.w.clone();w.extend_from_slice(&y.w);let t=tr(&w).unwrap();let d=data(w,&t);
  if (0..2).all(|i|(2..64).all(|k|d.l[i][k]==x.l[i][k]+y.l[i][k])){inc("stacking: longitudes additive to degree 5")}else{inc("ADDITIVITY FAILS")}
  let r=|d:&D|{let w=d.v.divd()?.at_minus1()-pm(&d.k1,&d.k2).at_minus1();assert!(w%16==0);Some((w/16).rem_euclid(2))};
  match r(&d){Some(z)if (z-r(x).unwrap()-r(y).unwrap()).rem_euclid(2)==0=>{inc("(8) ok");if r(x)==Some(1)||r(y)==Some(1){inc("(8) ok with some r=1")}}_=>inc("(8) FAILS")}}
 println!("string links {}",n);for(k,v)in &c{println!("  {}: {}",k,v);}println!("  m histogram {:?}",hm);}
