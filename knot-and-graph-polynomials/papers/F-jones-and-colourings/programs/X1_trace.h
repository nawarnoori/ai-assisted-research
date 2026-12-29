// Jones polynomial of a braid closure as a power series in x=t+1, truncated at x^D, modulo 3^K.
// Method: x*V_L = unit * sum_a t^a Tr(S_beta | Lambda^a E), with S_i = 1-h_i of Paper E, Section 3:
//   S_i: e_i -> (1-t)e_i - t e_{i+1},  e_{i+1} -> -e_i,  1 and e_i^e_{i+1} fixed.
//   S_i^{-1}: e_i -> -e_{i+1},  e_{i+1} -> (1-t^{-1})e_{i+1} - t^{-1} e_i.
#pragma once
#include <vector>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <algorithm>
using namespace std;
typedef int32_t I; typedef vector<int> Word;
static int D=9; static I MOD=59049; // 3^10
static inline I md(int64_t a){a%=MOD;return a<0?a+MOD:a;}
typedef vector<I> Ser;
static void mulT(const I*a,I*r){ // r = t*a = (x-1)a
  I prev=0; for(int k=0;k<D;k++){I c=a[k]; I v=prev-c; if(v<0)v+=MOD; r[k]=v; prev=c;} }
static void mulTi(const I*a,I*r){ // r = t^{-1} a = -(1+x+..)a
  I s=0; for(int k=0;k<D;k++){s+=a[k]; if(s>=MOD)s-=MOD; r[k]=s?MOD-s:0;} }
static Ser traceSeries(int n,const Word&w,int amax=-1){
  Ser tot(D+0,0); vector<I> ta(D),tb(D),na(D),nb(D);
  if(amax<0) amax=n/2;
  for(int a=0;a<=n/2;a++){
    vector<int> st; vector<int> id(1<<n,-1);
    for(int m=0;m<(1<<n);m++) if(__builtin_popcount(m)==a){id[m]=st.size();st.push_back(m);}
    size_t N=st.size(); // matrix rows = basis state, cols = N, each a series; layout [row][col][k]
    vector<I> M(N*N*D,0); for(size_t i=0;i<N;i++) M[(i*N+i)*D]=1;
    for(int g:w){ int i=abs(g)-1; // strands i,i+1
      for(size_t r=0;r<N;r++){ int m=st[r]; if((m>>i&1)&&!(m>>(i+1)&1)){
        size_t q=id[m^(3<<i)]; I*A=&M[r*N*D],*B=&M[q*N*D]; // A: coeff of e_i, B: coeff of e_{i+1}
        for(size_t c=0;c<N;c++,A+=D,B+=D){
          if(g>0){ mulT(A,ta.data()); for(int k=0;k<D;k++){int64_t x=(int64_t)A[k]-ta[k]-B[k]; if(x<0)x+=MOD; if(x<0)x+=MOD; A[k]=x; B[k]=ta[k]?MOD-ta[k]:0;} }
          else { mulTi(B,tb.data()); for(int k=0;k<D;k++){int64_t y=(int64_t)B[k]-tb[k]-A[k]; if(y<0)y+=MOD; if(y<0)y+=MOD; A[k]=tb[k]?MOD-tb[k]:0; B[k]=y;} }
        }}}
    }
    Ser tr(D,0); for(size_t i=0;i<N;i++) for(int k=0;k<D;k++) tr[k]=md((int64_t)tr[k]+M[(i*N+i)*D+k]);
    auto addt=[&](int e){Ser u=tr,v(D);for(int k=0;k<e;k++){mulT(u.data(),v.data());u=v;} for(int k=0;k<D;k++)tot[k]=md((int64_t)tot[k]+u[k]);};
    addt(a); if(n-a!=a) addt(n-a);
  }
  if(tot[0]!=0){fprintf(stderr,"not divisible by x\n");exit(1);}
  return Ser(tot.begin()+1,tot.end()); // c_0..c_{D-2}
}
static int v3(I a){ if(a==0) return 99; int v=0; while(a%3==0){a/=3;v++;} return v;}
static Word fullTwist(int lo,int m,int k){Word w; for(int r=0;r<m*k;r++)for(int i=lo;i<lo+m-1;i++)w.push_back(i); return w;}
static Word inv(const Word&w){Word r(w.rbegin(),w.rend()); for(int&g:r)g=-g; return r;}
static void app(Word&a,const Word&b){a.insert(a.end(),b.begin(),b.end());}
