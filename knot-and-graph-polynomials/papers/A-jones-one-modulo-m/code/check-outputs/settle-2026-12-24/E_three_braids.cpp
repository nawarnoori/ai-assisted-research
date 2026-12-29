// Paper A uses this for the computation on all closed 3-braids of up to 14 letters (made by a referee). How to run it: see README.md of the paper folder.
// Independent check of Result 13 (referee E). Every freely reduced word of 1..L letters in
// the 3-strand braid group; the Jones polynomial of the closure is computed in the
// 5-dimensional Temperley-Lieb algebra (not with the Burau matrix). For every knot closure
// the gcd g of the coefficients of V-1 is found. g = 0 means V = 1. The braid is recognised
// as an unknot by its conjugacy class: B_3 modulo its centre is the free product Z/2 * Z/3,
// and by Birman and Menasco a closed 3-braid is the unknot exactly when it is conjugate to
// s1 s2, s1^-1 s2^-1 or s1 s2^-1.
//   g++ -O2 -o PROGRAM E_three_braids.cpp && PROGRAM 14
//   PROGRAM L sample  prints every 997th knot word with its polynomial, for SageMath.
#include <bits/stdc++.h>
using namespace std;
const int R=160, C=R/2;            // powers of A from -80 to 79
typedef array<array<int,R>,5> St;  // basis 1, e1, e2, e1e2, e2e1
int L; bool sampling; long nodes=0,knots=0,ones=0,bad=0,oneNotUnknot=0,unknotNotOne=0; map<int,long> gs;
int word_[32];
static void addE(const St&s,int i,St&o){ // o = s*e_i
  for(auto&x:o)x.fill(0);
  auto add=[&](int to,int from,bool d){ if(!d){for(int k=0;k<R;k++)o[to][k]+=s[from][k];}
    else for(int k=2;k<R-2;k++)o[to][k]-=s[from][k-2]+s[from][k+2]; };
  if(i==1){add(1,0,0);add(1,1,1);add(4,2,0);add(1,3,0);add(4,4,1);}
  else {add(2,0,0);add(3,1,0);add(2,2,1);add(3,3,1);add(2,4,0);}
}
static bool unknot(int n,int e){
  string w; // letters x (order 2), y, Y (order 3)
  auto push=[&](char c){ while(true){ if(w.empty()){w=c;return;} char b=w.back();
      if(c=='x'){ if(b=='x'){w.pop_back();return;} w+=c;return;}
      if(b=='x'){w+=c;return;}
      w.pop_back(); if(b!=c)return; c=(c=='y')?'Y':'y'; } };
  for(int i=0;i<n;i++){ const char*s= word_[i]==1?"Yx":word_[i]==2?"xY":word_[i]==-1?"xy":"yx"; push(s[0]);push(s[1]);}
  // cyclic reduction
  while(w.size()>1){ char a=w[0],b=w.back(); if((a=='x')!=(b=='x'))break;
    if(a=='x'){w=w.substr(1,w.size()-2);continue;}
    w.pop_back(); if(a!=b){w=w.substr(1);} else w[0]=(a=='y')?'Y':'y'; }
  if(w=="y"&&e==2)return true; if(w=="Y"&&e==-2)return true;
  return e==0&&(w=="Yxyx"||w=="xyxY"||w=="yxYx"||w=="xYxy");
}
void rec(int n,const St&s,int e,array<int,3> p){
  if(n){ nodes++;
    if(p[0]!=0&&p[1]!=1&&p[2]!=2){ knots++;
      array<int,R> b; b.fill(0);
      for(int k=4;k<R-4;k++) b[k]=s[0][k-4]+2*s[0][k]+s[0][k+4]-s[1][k-2]-s[1][k+2]-s[2][k-2]-s[2][k+2]+s[3][k]+s[4][k];
      int sg=(e%2)?-1:1; int g=0; 
      for(int k=0;k<R;k++){ int c=sg*b[k]; if(k-C==3*e)c-=1; g=__gcd(g,abs(c)); }
      bool u=unknot(n,e);
      if(g==0){ones++; if(!u)oneNotUnknot++;} else { if(u)unknotNotOne++; gs[g]++; if(g>1){bad++; printf("g=%d:",g);for(int i=0;i<n;i++)printf(" %d",word_[i]);puts("");} }
      if(sampling&&knots%997==0){ for(int i=0;i<n;i++)printf("%d ",word_[i]); printf("|"); for(int k=0;k<R;k++)if(b[k])printf(" %d:%d",(3*e-(k-C))/4,sg*b[k]); puts(""); }
    } }
  if(n==L)return;
  for(int g:{1,-1,2,-2}){ if(n&&word_[n-1]==-g)continue;
    word_[n]=g; int i=abs(g),sg=g>0?1:-1; St t,o; addE(s,i,t);
    for(int j=0;j<5;j++){o[j].fill(0); for(int k=1;k<R-1;k++) o[j][k]=s[j][k-sg]+t[j][k+sg];}
    auto q=p; swap(q[i-1],q[i]); rec(n+1,o,e+sg,q); }
}
int main(int c,char**v){ L=atoi(v[1]); sampling=c>2; St s; for(auto&x:s)x.fill(0); s[0][C]=1; rec(0,s,0,{0,1,2});
  fprintf(stderr,"words of length 1..%d: %ld, knot closures: %ld, with V = 1: %ld, of these not the unknot: %ld, unknots with V != 1: %ld, knots with g >= 2: %ld\n",L,nodes,knots,ones,oneNotUnknot,unknotNotOne,bad); }
