// Jones polynomial of closed braids from planar matchings (Kauffman states), expanded at t=-1.
// Input lines: n X l a_1..a_l. Output: v_0..v_{X-1} mod P with V_L(s) = sum v_j x^j, x=t+1, s = I*sqrt(1-x).
#include <bits/stdc++.h>
#include <cassert>
using namespace std; typedef unsigned long long u; const u P=2147483629ULL;
u pw(u a,u e){u r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
int X; typedef vector<u> S;
S mul(const S&a,const S&b){S c(X,0);for(int i=0;i<X;i++)if(a[i])for(int j=0;i+j<X;j++)c[i+j]=(c[i+j]+a[i]*b[j])%P;return c;}
S neg(S a){for(u&z:a)z=(P-z)%P;return a;}
int main(){ u I=0;for(u g=2;;g++){I=pw(g,(P-1)/4);if(I*I%P==P-1)break;}
 if(I>P-I)I=P-I; printf("I %llu\n",I);fflush(stdout); int n,l,Xo;
 while(scanf("%d %d %d",&n,&Xo,&l)==3){ X=Xo+1; vector<int>w(l);for(int&z:w)scanf("%d",&z);
  S s(X,0),si; u c=1; for(int k=0;k<X;k++){s[k]=I*c%P; /* binom(1/2,k)(-1)^k */ u num=(1+2*P-2*(u)k)%P; c=c*num%P*pw(2*(k+1),P-2)%P; c=(P-c)%P;}
  // s^-1 = s^3/t^2 ; t=-(1-x), t^-2 = sum (k+1)x^k
  S g(X);for(int k=0;k<X;k++)g[k]=k+1; si=mul(mul(s,mul(s,s)),g); 
  {S one=mul(s,si);assert(one[0]==1);for(int k=1;k<X;k++)assert(one[k]==0);S t=mul(s,s);assert(t[0]==P-1&&(X<2||t[1]==1)&&(X<3||t[2]==0));}
  S del(X);for(int k=0;k<X;k++)del[k]=(2*P-s[k]-si[k])%P;
  typedef vector<signed char> M; map<M,int> id; vector<M> ms; vector<vector<array<int,2>>> act;
  auto get=[&](const M&m){auto it=id.find(m);if(it!=id.end())return it->second;int k=ms.size();id[m]=k;ms.push_back(m);act.push_back(vector<array<int,2>>(n,{-1,0}));return k;};
  M m0(2*n);for(int i=0;i<n;i++){m0[i]=n+i;m0[n+i]=i;} vector<S> v(1,S(X,0)); v[get(m0)][0]=1;
  int e=0; for(int q:w){ int i=abs(q)-1; e+=q>0?1:-1; const S&co=q>0?s:si; int N=v.size(); vector<S> r=v;
    for(int k=0;k<N;k++){ bool z=true;for(u y:v[k])if(y){z=false;break;} if(z)continue;
      if(act[k][i][0]<0){M m=ms[k];int lp=0;if(m[i]==i+1)lp=1;else{int a=m[i],b=m[i+1];m[a]=b;m[b]=a;m[i]=i+1;m[i+1]=i;}int d=get(m);act[k][i]={d,lp};}
      int d=act[k][i][0]; S y=mul(v[k],co); if(act[k][i][1])y=mul(y,del); if((int)r.size()<=d)r.resize(d+1,S(X,0)); for(int h=0;h<X;h++)r[d][h]=(r[d][h]+y[h])%P; }
    v=r; }
  vector<S> dp(1,S(X,0));dp[0][0]=1;for(int k=0;k<n;k++)dp.push_back(mul(dp.back(),del));
  S Z(X,0);for(size_t k=0;k<v.size();k++){vector<char>se(2*n,0);int lo=0;for(int p=0;p<2*n;p++)if(!se[p]){lo++;int q=p;do{se[q]=1;int r=ms[k][q];se[r]=1;q=r<n?r+n:r-n;}while(q!=p);}
    S y=mul(v[k],dp[lo]);for(int h=0;h<X;h++)Z[h]=(Z[h]+y[h])%P;}
  // divide by delta=-s^-1 x, multiply by (-s)^e
  assert(Z[0]==0); S y(X,0);for(int h=0;h+1<X;h++)y[h]=Z[h+1]; y=neg(mul(y,s)); for(int k=0;k<abs(e);k++)y=neg(mul(y,e>0?s:si));
  for(int h=0;h<Xo;h++)printf("%llu ",y[h]); puts(""); fflush(stdout);} }
