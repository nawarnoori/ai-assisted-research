// mu(1122) from the diagram (Milnor's algorithm, Magnus expansion up to degree 3) against a_3, for closed braids with two components and lk=0.
include!("R6_core.rs");
type G=[i64;16]; // word of length n in letters 0,1 has index 2^n + binary value
fn one()->G{let mut g=[0;16];g[1]=1;g}
fn mul(a:&G,b:&G)->G{let mut r=[0;16];for n in 0..4usize{for m in 0..4-n{for x in 0..1usize<<n{let u=a[(1<<n)+x];if u!=0{for y in 0..1usize<<m{r[(1<<(n+m))+(x<<m)+y]+=u*b[(1<<m)+y];}}}}}r}
fn inv(a:&G)->G{let mut n=*a;n[1]=0;for x in n.iter_mut(){*x=-*x;}let mut r=one();let mut p=one();for _ in 0..3{p=mul(&p,&n);for j in 0..16{r[j]+=p[j];}}r}
fn main(){let mut g=Rng(77);let mut hist=std::collections::BTreeMap::new();let mut n=0;
 while n<20000{let m=3+g.below(3);let w:Vec<Ev>=(0..m+3+g.below(12)).map(|_|X(g.below(m-1),if g.p(0.5){1}else{-1})).collect();let d=closure(m,&w);let f=info(&d,0);if f.nc!=2||lk(&f,0,1)!=0{continue;}
  // arcs: (component, index of arc); an arc ends at an under crossing
  let mut over:HashMap<usize,(usize,usize)>=HashMap::new();let mut na=[0usize;2];
  for c in 0..2{let u=f.code[c].iter().filter(|x|!x.1).count().max(1);na[c]=u;let mut k=0;for (e,o) in &f.code[c]{if *o{over.insert(*e,(c,k%u));}else{k+=1;}}}
  let gen=|c:usize|{let mut x=one();x[2+c]=1;x};
  let mut arc:Vec<Vec<G>>=(0..2).map(|c|vec![gen(c);na[c]]).collect();let mut lon=[one();2];
  for _ in 0..4{let mut new=arc.clone();for c in 0..2{let mut l=one();let mut k=0;for (e,o) in &f.code[c]{if !*o{let (oc,oi)=over[e];let x=if f.sign[*e]>0{arc[oc][oi]}else{inv(&arc[oc][oi])};l=mul(&l,&x);k+=1;if k<na[c]{new[c][k]=mul(&mul(&inv(&l),&gen(c)),&l);}}}
    let sw:i32=f.sign.iter().enumerate().filter(|(e,s)|**s!=0&&f.comp[*e]==[c,c]).map(|x|*x.1).sum();for _ in 0..sw.abs(){l=mul(&l,&if sw>0{inv(&gen(c))}else{gen(c)});}lon[c]=l;}arc=new;}
  // coefficient of X1X1X2 in the longitude of component 2 and of X2X2X1 in that of component 1; terms of lower degree vanish
  for c in 0..2{for j in 2..8{assert!(lon[c][j]==0,"degree {} {:?}",j,lon[c]);}}
  let m1=lon[1][8+0b001];let m2=lon[0][8+0b110];let a=a3(&f);assert!(m1.abs()==a.abs()&&m2.abs()==a.abs(),"{} {} {}",m1,m2,a);
  *hist.entry((if a==0{0}else{m1/a},a)).or_insert(0)+=1;n+=1;}
 println!("{} links; |mu(1122)|=|a_3| for all; (mu/a_3, a_3): count {:?}",n,hist);}
