include!("M5_core.rs");
fn main(){
 for(n,b)in [(2usize,vec![1,1,1]),(2,vec![-1,-1,-1]),(3,vec![1,-2,1,-2]),(2,vec![1,1]),(3,vec![1,-2,1,-2,-2])]{let w=braid(n,&b);let t=trace(&w,&[]);let j=jones(&w);
  println!("braid {:?}: components {} writhe {} 2lk {} V (exponents of A, t=A^-4) lo {} {:?}",b,t.nc,t.writhe,t.lk2,j.lo,j.c);
  if t.nc==2&&t.lk2==0{let l=longs(&t);println!("   mu(1122) {} mu(2211) {} alex {:?}",sm(&l[1],"112"),sm(&l[0],"221"),alex(&t));}}
 // the generators of step (11)
 for mir in [1,-1]{let b:Vec<i32>=[1,-3,-2,3,1,-2,-3,1,2,2].iter().map(|x|x*mir).collect();let w=braid(4,&b);
  // bottom of strand k (1..4): port 2 of the k-th cup
  for cut in [[0usize,1],[1,2]]{let st=[4*cut[0]+2,4*cut[1]+2];let st:Vec<usize>=st.to_vec();
   // start at the edge above the cup: use the cup's own through-map backwards, i.e. enter the cup from its other end
   let st:Vec<usize>=st.iter().map(|p|p+1).collect();let t=trace(&w,&st);let l=longs(&t);let p=wpoly(&w).unwrap();
   println!("rho mirror {} cut {:?}: comps {} lk2 {} m {} (l1:122 {}) eps1 {} eps2 {} W(-1) {} v {} {} alex {:?}",mir,cut,t.nc,t.lk2,sm(&l[1],"112"),sm(&l[0],"122"),sm(&l[1],"21111"),sm(&l[0],"12222"),p.at_minus1(),jones(&keep(&w,&t,0)).at_minus1(),jones(&keep(&w,&t,1)).at_minus1(),alex(&t));}}
 // small checks of the families
 let mut g=Rng(12345);let _=HashSet::<u8>::new();let _:BTreeMap<u8,u8>=BTreeMap::new();let _=std::io::stdout().flush();
 for tw in -3..4{let w0=braid(2,&[1]);let t=trace(&w0,&[]);for c in [[true,true],[true,false]]{let w=double(&w0,&t,0,&c,tw);let t=trace(&w,&[]);if t.nc==2&&t.lk2==0{let l=longs(&t);println!("Bing double of a 1-crossing unknot, twist {} clasps {:?}: m {} V(-1)=0 {}",tw,c,sm(&l[1],"112"),wpoly(&w).is_some());}}}
 let mut w=vec![];tangle(0,&mut w,&mut g,2,3);println!("{} {}",finish(&mut w,60),show(&w));}
