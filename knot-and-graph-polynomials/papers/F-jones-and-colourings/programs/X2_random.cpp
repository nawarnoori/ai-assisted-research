// Random search for a violation of Theorem 2 (p=3) and of Proposition 8 (p=2), with the Temperley-Lieb program.
// usage: X2_random seed seconds. Families: 0 products of conjugates of blocks (sigma^(+-3k), full twists of 2..n strands to
// powers that act trivially on 3-colours, half-twist chains), 1 the same with random letters inserted, 2 random braids with
// exponents divisible by 3 mixed with random letters, 3 conjugated blocks with infinite order parts on 3, 5, 7 strands.
#include "X2_tl.h"
#include <chrono>
int f(int d){return min(d,(d+1)/2+2);} int e3(int d,int j){return j==0?d:j>=f(d)?0:max(d-2*j+1,1);}
int comps(int n,const Word&w){vector<int>p(n);for(int i=0;i<n;i++)p[i]=i;for(int g:w)swap(p[abs(g)-1],p[abs(g)]);vector<int>s(n,0);int c=0;for(int i=0;i<n;i++)if(!s[i]){c++;for(int j=i;!s[j];j=p[j])s[j]=1;}return c;}
int main(int c,char**v){mt19937_64 R(atoi(v[1]));double lim=atof(v[2]);auto rnd=[&](int a){return (int)(R()%a);};const int D=9;const U M3=3486784401ULL,M2=1ULL<<31;
 vector<TL*>A(10),B(10);for(int n=2;n<=9;n++){A[n]=new TL(n,D,M3);B[n]=new TL(n,D,M2);}
 map<int,vector<int>>mn,m2;map<int,long>cnt,c2;long fam[4]={0},bad=0,bad2=0,tot=0;auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<lim){
  int n=2+rnd(8),F=rnd(4);Word w;auto L=[&]{return (1+rnd(n-1))*(rnd(2)?1:-1);};
  int nb=1+rnd(n<6?8:5);
  for(int b=0;b<nb;b++){Word x;int ty=F==2?0:F==3?1:rnd(2);
   if(ty==0||n==2){int i=1+rnd(n-1),k=3*(1+rnd(3))*(rnd(2)?1:-1);if(F==2&&rnd(3)==0)k=1+rnd(2);for(int q=0;q<abs(k);q++)x.push_back(k>0?i:-i);}
   else{int m=F==3?min(n,3+2*rnd(3)):2+rnd(n-1);if(m%2==0&&F==3)m--;int lo=1+rnd(n-m+1);int pw=m%2?2*m:(m==2?3:3*m);if(F==0&&rnd(3)==0)pw=m;int s=rnd(2)?1:-1;
     for(int q=0;q<pw;q++)for(int i=0;i<m-1;i++)x.push_back(s>0?lo+i:lo+i);if(s<0){reverse(x.begin(),x.end());for(int&g:x)g=-g;}}
   Word g;int cl=rnd(3)?rnd(2*n):0;for(int q=0;q<cl;q++)g.push_back(L());
   for(int q=cl-1;q>=0;q--)w.push_back(-g[q]);w.insert(w.end(),x.begin(),x.end());w.insert(w.end(),g.begin(),g.end());
   if(F==1&&rnd(2))w.push_back(L());}
  int d=dp(n,w,3);auto r=A[n]->jones(w);tot++;fam[F]++;auto&m=mn[d];if(m.empty())m.assign(D,99);cnt[d]++;bool bd=false;
  for(int j=0;j<D;j++){int e=val(r[j],3,20);if(e<min(20,e3(d,j)))bd=true;}
  // three choices of the exponent a, for the minima
  Ser q=r;for(int z=0;z<3;z++){for(int j=0;j<D;j++)m[j]=min(m[j],val(q[j],3,20));Ser y(D);for(int j=0;j<D;j++)y[j]=((j?q[j-1]:0)+M3-q[j])%M3;q=y;}
  if(bd){bad++;printf("VIOLATION p=3 n=%d d=%d:",n,d);for(int g:w)printf(" %d",g);puts("");}
  if(tot%4==0){int d2=comps(n,w)-1;auto s=B[n]->jones(w);auto&m=m2[d2];if(m.empty())m.assign(D,99);c2[d2]++;for(int j=0;j<D;j++){int e=val(s[j],2,31);m[j]=min(m[j],e);if(e<d2-j){bad2++;printf("VIOLATION p=2 n=%d d2=%d\n",n,d2);break;}}}
 }
 printf("links %ld (families %ld %ld %ld %ld), violations p=3: %ld; p=2 tested on a quarter, violations: %ld\n",tot,fam[0],fam[1],fam[2],fam[3],bad,bad2);
 puts("p=3:  d  links | min v_3(c_j), j=0.. ; bound e(d,j) in brackets if different");for(auto&[d,m]:mn){printf("%2d %8ld |",d,cnt[d]);for(int j=0;j<D;j++){printf(" %d",m[j]);if(m[j]!=e3(d,j))printf("[%d]",e3(d,j));}puts("");}
 puts("p=2:  d_2  links | min v_2(c_j)");for(auto&[d,m]:m2){printf("%2d %8ld |",d,c2[d]);for(int j=0;j<D;j++)printf(" %d",m[j]);puts("");}}
