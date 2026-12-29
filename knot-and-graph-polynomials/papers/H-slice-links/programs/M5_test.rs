include!("M5_core.rs");
fn main(){let a:Vec<String>=std::env::args().collect();let fam=a[1].clone();let secs:u64=a[2].parse().unwrap();let seed:u64=a[3].parse().unwrap();let lim:usize=a[4].parse().unwrap();
 let mut g=Rng(seed.wrapping_mul(0x9E3779B97F4A7C15)|1);for _ in 0..20{g.n();}
 let t0=std::time::Instant::now();let mut out=std::io::BufWriter::new(std::fs::File::create(&a[5]).unwrap());
 let(mut made,mut two,mut det0,mut bad,mut neq,mut maxm,mut a3n,mut knotted,mut badmod4)=(0u64,0u64,0u64,0u64,0u64,0i128,0u64,0u64,0u64);
 let mut cls:BTreeMap<(i128,i128,i128,bool),u64>=BTreeMap::new();let mut seen:HashSet<String>=HashSet::new();let mut hist:BTreeMap<i128,u64>=BTreeMap::new();
 while t0.elapsed().as_secs()<secs{made+=1;let mut w=vec![];
  match fam.as_str(){
   "mont"=>{let r=2+g.r(3);tangle(0,&mut w,&mut g,0,4);for _ in 1..r{tangle(4,&mut w,&mut g,0,4);w.push(Cap(3));w.push(Cap(2));}if !finish(&mut w,lim){continue}}
   "alg"=>{tangle(0,&mut w,&mut g,3,3);if !finish(&mut w,lim){continue}}
   "rand"=>{let n=[6,8][g.r(2)];for i in 0..n/2{w.push(Cup(2*i));}let k=8+g.r(16);for _ in 0..k{w.push(X(g.r(n-1),g.b()));}let mut q=n;while q>4{w.push(Cap(g.r(q-1)));q-=2;}if !finish(&mut w,lim){continue}}
   "braid"=>{let n=3+g.r(4);let k=8+g.r(14);let mut b=vec![];for _ in 0..k{let x=1+g.r(n-1) as i32;b.push(if g.b(){x}else{-x});}w=braid(n,&b);}
   "wh"=>{let n=2+g.r(3);let k=2+g.r(7);let mut b=vec![];for _ in 0..k{let x=1+g.r(n-1) as i32;b.push(if g.b(){x}else{-x});}let w0=braid(n,&b);let t=trace(&w0,&[]);if t.nc!=2{continue}
     let c=g.r(2);w=double(&w0,&t,c,&[g.b()],g.r(13) as i32-6);}
   "bing"=>{let n=2+g.r(2);let k=1+g.r(5);let mut b=vec![];for _ in 0..k{let x=1+g.r(n-1) as i32;b.push(if g.b(){x}else{-x});}let w0=braid(n,&b);let t=trace(&w0,&[]);if t.nc!=1{continue}
     w=double(&w0,&t,0,&[g.b(),g.b()],g.r(17) as i32-8);}
   _=>panic!()}
  if w.iter().filter(|o|matches!(o,X(..))).count()>lim{continue}
  let Some(t)=lk0(&w)else{continue};two+=1;let Some(p)=wpoly(&w)else{continue};det0+=1;
  if t.under.iter().any(|u|u.len()>200){continue}
  let r=analyse(&w,&t,p);let key=format!("{:?}{}{}{}",r.poly,r.m,r.v1,r.v2);if !seen.insert(key){continue}
  if let Some((a3,z))=alex(&t){a3n+=1;assert!(a3.abs()==r.m.abs()&&z,"a3 {} m {} {}",a3,r.m,show(&w));}
  let v=r.v1*r.v2;if r.v1!=1||r.v2!=1{knotted+=1}
  if r.m%4!=0{badmod4+=1;}
  let ok=(r.w-v-16*(r.m/4)).rem_euclid(32)==0&&r.m%4==0&&(r.e1+r.e2-r.m/4).rem_euclid(2)==0;if !ok{bad+=1;println!("COUNTEREXAMPLE {} m{} e{} {} W{} v{}",show(&w),r.m,r.e1,r.e2,r.w,v);}
  if (r.w-v).rem_euclid(32)!=0{neq+=1;}maxm=maxm.max(r.m.abs());*hist.entry(r.m.abs()).or_insert(0)+=1;
  *cls.entry(((r.m/4).rem_euclid(2),r.e1.rem_euclid(2),r.e2.rem_euclid(2),r.m==0)).or_insert(0)+=1;
  writeln!(out,"{} {} {} {} {} {} | {}",r.m,r.e1,r.e2,r.w,r.v1,r.v2,show(&w)).unwrap();}
 println!("family {} seed {} limit {}: made {}, two components with linking number 0: {}, of these V(-1)=0: {}, different (W,mu,v1,v2): {}",fam,seed,lim,made,two,det0,seen.len());
 println!("  counterexamples {}  (mu not divisible by 4: {})  W-v not 0 mod 32: {}  a knotted component with V(-1)!=1: {}  a_3 and Delta(-1)=0 confirmed by the Alexander matrix: {}  largest |mu| {}",bad,badmod4,neq,knotted,a3n,maxm);
 let z=hist.get(&0).unwrap_or(&0);let f:u64=hist.iter().filter(|x|x.0%8==4).map(|x|x.1).sum();let e:u64=hist.iter().filter(|x|x.0%8==0&&*x.0!=0).map(|x|x.1).sum();
 println!("  mu=0: {}  mu=4 mod 8: {}  mu=0 mod 8, not 0: {}",z,f,e);
 println!("  classes (mu/4 mod 2, eps1 mod 2, eps2 mod 2, mu=0): {:?}",cls);println!("  |mu| histogram: {:?}",hist);}
