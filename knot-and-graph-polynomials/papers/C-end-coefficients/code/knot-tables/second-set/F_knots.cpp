// Used for: Section sec:computations, tables of knots and links.
// Build and run: see README.md of the folder code.
// ./F_knots DUMP   Own full state sum over all 2^n states (Gray order free, n<=14) for every table knot; tests Theorems A, B and the proof steps.
#include "F_common.hpp"
int main(int c,char**v){ ifstream f(v[1]); string line; map<string,long> C; map<int,array<int,3>> mx; map<string,string> ex; auto hit=[&](string k,string nm){C[k]++; if(!ex.count(k))ex[k]=nm;};
 while(getline(f,line)){ stringstream s(line); string nm; int n; s>>nm>>n; Diagram D; D.x.resize(n); for(auto&x:D.x)for(int&a:x)s>>a; string bar; s>>bar; vector<long> reg; long t; while(s>>t)reg.push_back(t);
  D.pa.assign(n,0); D.link(); int W=6*n+9,off=3*n+4; vector<vector<long>> num(n+1,vector<long>(n+3,0)); // num[b][circles]
  // PD convention: a = incoming under strand, slots anticlockwise; A opening joins (a,b),(c,d) = pairing 0
  vector<int> st(4*n,-1); for(int H=0;H<1<<n;H++){ int k=0; for(int i=0;i<4*n;i++) if(st[i]!=H){k++; int a=i>>2,b=i&3; while(st[4*a+b]!=H){int p=(H>>a&1)?3-b:(b^1); st[4*a+b]=st[4*a+p]=H; int na=D.oc[a][p],nb=D.os[a][p];a=na;b=nb;}} num[__builtin_popcount(H)][k]++; }
  vector<long> P(W,0); for(int b=0;b<=n;b++)for(int k=1;k<=n+2;k++) if(num[b][k]){ long bin=1;int m=k-1; for(int j=0;j<=m;j++){ P[off+n-2*b+2*m-4*j]+=(m&1?-bin:bin)*num[b][k]; bin=bin*(m-j)/(j+1);} }
  int lo=0,hi=W-1; while(!P[lo])lo++; while(!P[hi])hi--; int d=n-(hi-lo)/4; long e1=labs(P[lo]),e2=labs(P[hi]);
  vector<long> mine; for(int i=lo;i<=hi;i+=4) if(P[i]) mine.push_back(P[i]); auto same=[&](vector<long> a){ if(a==reg) return true; for(long&x:a)x=-x; return a==reg; }; vector<long> r2(mine.rbegin(),mine.rend());
  vector<long> alt; // V has t=A^-4, sign (-1)^writhe: same list reversed up to one sign
  hit("knots",nm); if(!same(r2)&&!same(mine)) hit("DIFFERS FROM REGINA",nm);
  Side A=D.side(0),B=D.side(1); int g=(n+2-A.circles-B.circles)/2; auto ta=tab(A.loops),tb=tab(B.loops); long fa=fsum(ta,(1u<<ta.size())-1),fb=fsum(tb,(1u<<tb.size())-1);
  long ca=P[n+2*A.circles-2+off],cb=P[-n-2*B.circles+2+off]; if(labs(fa)!=labs(ca)||labs(fb)!=labs(cb)) hit("FAIL Bae-Morton",nm); if(((A.circles-1)&1?-fa:fa)!=ca) hit("FAIL sign",nm);
  if(jointrank(A,B)>2*g) hit("FAIL joint rank",nm); if(d<g) hit("FAIL d>=g",nm); if((ca==0)+(cb==0)>d-g||((d>g)&&ca&&cb)) hit("FAIL zero count",nm);
  long E=max(e1,e2),e=min(e1,e2); auto&m=mx[n]; if(d==2)m[0]=max<int>(m[0],E); if(d==3)m[1]=max<int>(m[1],E); if(d==4)m[2]=max<int>(m[2],e);
  if(d<=3){ hit("d<=3",nm); hit("d="+to_string(d)+" g="+to_string(g)+" zeros="+to_string((ca==0)+(cb==0)),nm); if(e!=1) hit("FAIL Theorem A",nm);} if(d==2&&E>(n-2)/3) hit("FAIL Theorem B",nm);
  if(g==2&&((labs(fa)>=2&&B.loops.size())||(labs(fb)>=2&&A.loops.size()))) hit("FAIL Lemma 2",nm); if(g==2&&(labs(fa)==2||labs(fb)==2)) hit("Lemma 2 applies",nm);
  if(d==4&&e>1) hit("d=4, no end +-1, g="+to_string(g)+" zeros="+to_string((ca==0)+(cb==0)),nm); }
 for(auto&k:C) printf("%s: %ld (first %s)\n",k.first.c_str(),k.second,ex[k.first].c_str());
 for(auto&k:mx) printf("c=%d larger end d=2: %d, d=3: %d; smaller end d=4: %d\n",k.first,k.second[0],k.second[1],k.second[2]); }
