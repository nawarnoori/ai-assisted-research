include!("M5_core.rs");
// Pretzel links with sum 1/p_i = 0: theorem, Lemma 10.1, Lemma 10.2 and the corollary, with the Alexander polynomial of the Seifert manifold.
fn delta(p:&[i64])->(i128,i128,i128,i128){let gcd=|mut a:i64,mut b:i64|{while b!=0{let c=a%b;a=b;b=c}a.abs()};let a=p.iter().fold(1,|x,y|x/gcd(x,*y)*y.abs());
 let mut c=vec![1i128];let m=|c:&mut Vec<i128>,k:usize|{let n=c.len();c.resize(n+k,0);for i in (0..n+k).rev(){c[i]=(if i>=k{c[i-k]}else{0})-c[i];}};
 for _ in 0..p.len()-2{m(&mut c,a as usize)}m(&mut c,1);m(&mut c,1);
 for x in p{let k=(a/x.abs()) as usize;let n=c.len();let mut q=vec![0i128;n-k];for i in (0..n-k).rev(){q[i]=c[i+k]+if i+k<n-k{q[i+k]}else{0};}for i in 0..k{assert!(c[i]==-q.get(i).copied().unwrap_or(0));}c=q;}
 let n=c.len()-1;assert!(n%2==0);let h=n as i128/2;let mut s:i128=c.iter().sum();let sg=if s<0{-1}else{1};s*=sg;let(mut i4,mut d2,mut m1)=(0,0,0);
 for(k,x)in c.iter().enumerate(){let e=k as i128-h;let x=x*sg;d2+=x*e*(e-1);m1+=if e%2==0{x}else{-x};match e.rem_euclid(4){0=>i4+=x,2=>i4-=x,_=>{}}}(s,i4,d2,m1)}
fn main(){let _=(HashSet::<u8>::new(),std::io::stdout().flush(),Rng(1).b(),std::mem::size_of::<BTreeMap<u8,u8>>());
 let a:Vec<String>=std::env::args().collect();let lim:i64=a[1].parse().unwrap();let mut st:Vec<Vec<i64>>=vec![vec![]];let mut c=[0u64;8];let mut mx=0;
 while let Some(p)=st.pop(){let used:i64=p.iter().map(|x|x.abs()).sum();
  if p.len()>=3{let l=p.iter().fold(1i64,|x,y|x*y.abs());if p.iter().map(|x|l/x).sum::<i64>()==0{
   // smallest among the rotations and reflections
   let r=p.len();let mut best=true;for s in 0..r{let q:Vec<i64>=(0..r).map(|i|p[(i+s)%r]).collect();let z:Vec<i64>=(0..r).map(|i|p[(s+r-i)%r]).collect();if q<p||z<p{best=false}}
   if best{c[0]+=1;let mut w=vec![];for(i,&k)in p.iter().enumerate(){let o=if i==0{0}else{4};w.push(Cup(o));w.push(Cup(o+2));for _ in 0..k.abs(){w.push(X(o+1,k>0));}if i>0{w.push(Cap(3));w.push(Cap(2));}}w.push(Cap(1));w.push(Cap(0));
    if let Some(t)=lk0(&w){let pw=wpoly(&w).expect("determinant not 0");let x=analyse(&w,&t,pw);let(d1,di,d2,m1)=delta(&p);c[1]+=1;let v=x.v1*x.v2;
     if x.m%4==0&&(x.w-v-4*x.m).rem_euclid(32)==0{c[2]+=1}else{println!("THEOREM FAILS {:?}",p)}
     if (d1-di-x.m).rem_euclid(8)==0{c[3]+=1}else{println!("COROLLARY FAILS {:?} {} {} m {}",p,d1,di,x.m)}
     if x.w.abs()==(d1-6*d2).abs(){c[4]+=1}else{println!("LEMMA 10.1 FAILS {:?} {} {} {}",p,x.w,d1,d2)}
     if m1.abs()==v.abs(){c[5]+=1}else{println!("LEMMA 10.2 FAILS {:?}",p)}
     if x.m.rem_euclid(8)==4{c[6]+=1}else if x.m!=0{c[7]+=1}mx=mx.max(x.m.abs());}}}}
  if p.len()<6{let cap=[30,30,30,30,12,6][p.len()];for k in 2..=cap.min(lim-used){for s in [k,-k]{let mut q=p.clone();q.push(s);st.push(q)}}}}
 println!("pretzel links with at most {} crossings, 3 to 6 columns, sum 1/p=0: {}; two components and linking number 0: {}",lim,c[0],c[1]);
 println!("  theorem ok {}  corollary ok {}  Lemma 10.1 ok {}  Lemma 10.2 ok {}  mu=4 mod 8: {}  mu=0 mod 8 not 0: {}  largest |mu| {}",c[2],c[3],c[4],c[5],c[6],c[7],mx);}
