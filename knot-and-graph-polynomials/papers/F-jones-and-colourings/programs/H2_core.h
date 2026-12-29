// H2 referee core, written without the author's routines.  A word is a product of letters +-i; the LAST letter acts first.
// V(word) = sum over A in {2..n} of t^|A| <A|S_word|A>, computed degree by degree on the exterior algebra.
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef vector<int> W; typedef long long ll; typedef vector<ll> Vc; typedef vector<Vc> Mx;
const int MOD=6561, X=6; typedef array<ll,X> P;
inline ll md(ll a,ll m){a%=m;return a<0?a+m:a;}
inline ll pw(ll b,ll e,ll m){ll r=1;b=md(b,m);for(;e;e>>=1,b=(__int128)b*b%m)if(e&1)r=(__int128)r*b%m;return r;}
inline ll inv(ll a,ll m){ll g=m,x=0,y=1,b=md(a,m);while(b){ll q=g/b,t=g-q*b;g=b;b=t;t=x-q*y;x=y;y=t;}if(g!=1){puts("NOINV");exit(1);}return md(x,m);}
struct Deg{int n,k;vector<int> S,pos,col;vector<vector<array<int,2>>> pr;};
inline Deg&deg(int n,int k){static map<pair<int,int>,Deg> C;auto&D=C[{n,k}];if(D.S.empty()){D.n=n;D.k=k;D.pos.assign(1<<n,-1);for(int A=0;A<1<<n;A++)if(__builtin_popcount(A)==k){D.pos[A]=D.S.size();D.S.push_back(A);}
  for(int A:D.S)if(!(A&1))D.col.push_back(D.pos[A]);D.pr.resize(n);for(int i=1;i<n;i++)for(int A:D.S)if((A>>(i-1)&1)&&!(A>>i&1))D.pr[i].push_back({D.pos[A],D.pos[A^(3<<(i-1))]});}return D;}
// letters: +-i crossing; 1000+i the operator h_i
inline P evalV(const W&w,int n){P out{};bool hasH=false;for(int l:w)hasH|=l>=1000; /* h_i is 0 in degree 0 */ for(int k=hasH?1:0;k<n;k++){Deg&D=deg(n,k);int R=D.S.size(),C=D.col.size();if(!C)continue;vector<int> M((size_t)R*C*X,0);
    for(int c=0;c<C;c++)M[((size_t)D.col[c]*C+c)*X]=1;
    if(k)for(size_t z=w.size();z--;){int l=w[z];bool H=l>=1000;int i=H?l-1000:abs(l);if(H){vector<int>N(M.size(),0);for(auto&q:D.pr[i]){int*a=&M[(size_t)q[0]*C*X],*b=&M[(size_t)q[1]*C*X],*A=&N[(size_t)q[0]*C*X],*B=&N[(size_t)q[1]*C*X];
          for(int c=0;c<C;c++)for(int j=0;j<X;j++){int v=((j?a[c*X+j-1]:0)-a[c*X+j]+b[c*X+j]+MOD)%MOD;A[c*X+j]=B[c*X+j]=v;}}M.swap(N);continue;}
      for(auto&q:D.pr[i]){int*a=&M[(size_t)q[0]*C*X],*b=&M[(size_t)q[1]*C*X];
        for(int c=0;c<C;c++,a+=X,b+=X){int h[X];if(l>0)for(int j=0;j<X;j++)h[j]=(j?a[j-1]:0)-a[j]+b[j];else{int s=0;for(int j=0;j<X;j++){s+=b[j];h[j]=a[j]-s;}}
          for(int j=0;j<X;j++){a[j]=(a[j]-h[j]+7*MOD)%MOD;b[j]=(b[j]-h[j]+7*MOD)%MOD;}}}}
    P s{};for(int c=0;c<C;c++)for(int j=0;j<X;j++)s[j]+=M[((size_t)D.col[c]*C+c)*X+j];
    for(int e=0;e<k;e++)for(int j=X-1;j>=0;j--)s[j]=(j?s[j-1]:0)-s[j];for(int j=0;j<X;j++)out[j]=md(out[j]+s[j],MOD);}return out;}
// the same value at t = z in F_p
inline ll evalVp(const W&w,int n,ll z,ll p){ll out=0,zi=inv(z,p);bool hasH=false;for(int l:w)hasH|=l>=1000;for(int k=hasH?1:0;k<n;k++){Deg&D=deg(n,k);int R=D.S.size(),C=D.col.size();if(!C)continue;vector<ll> M((size_t)R*C,0);for(int c=0;c<C;c++)M[(size_t)D.col[c]*C+c]=1;
    if(k)for(size_t y=w.size();y--;){int l=w[y];bool H=l>=1000;int i=H?l-1000:abs(l);if(H){vector<ll>N(M.size(),0);for(auto&q:D.pr[i])for(int c=0;c<C;c++)N[(size_t)q[0]*C+c]=N[(size_t)q[1]*C+c]=(z*M[(size_t)q[0]*C+c]+M[(size_t)q[1]*C+c])%p;M.swap(N);continue;}
      for(auto&q:D.pr[i])for(int c=0;c<C;c++){ll&a=M[(size_t)q[0]*C+c],&b=M[(size_t)q[1]*C+c];ll h=(z*a+b)%p;if(l<0)h=h*zi%p;a=md(a-h,p);b=md(b-h,p);}}
    ll s=0;for(int c=0;c<C;c++)s+=M[(size_t)D.col[c]*C+c];out=(out+s%p*pw(z,k,p))%p;}return out;}
// colours at t=-1:  sigma_i : (a,b)->(2a-b,a)
inline void act(Vc&y,int l,ll m){int i=abs(l)-1;ll a=y[i],b=y[i+1];if(l>0){y[i]=md(2*a-b,m);y[i+1]=a;}else{y[i]=b;y[i+1]=md(2*b-a,m);}}
inline Vc run(const W&w,Vc y,ll m){for(size_t z=w.size();z--;)act(y,w[z],m);return y;}
inline Vc reg(const Vc&y,ll m){int n=y.size();Vc a(n+1,0);for(int r=1;r<=n;r++)a[r]=md(y[r-1]-a[r-1],m);return a;}   // a[n]=0 iff y in W
inline Vc fromreg(const Vc&a,ll m){int n=a.size()-1;Vc y(n);for(int r=1;r<=n;r++)y[r-1]=md(a[r-1]+a[r],m);return y;}
inline ll form(const Vc&v,const Vc&y,ll m){auto a=reg(v,m);ll s=0;for(size_t k=1;k<v.size();k++)s=(s+a[k]*(y[k]-y[k-1]+m))%m;return s;}
struct Sm{vector<int> e;Mx V;}; // V columns are vectors of W (colours); e = 3-exponent (capped) of the invariant factors of (B-1)|W
inline Sm smith(const W&w,int n){const ll m=MOD;int r=n-1;Mx A(r,Vc(r)),V(r,Vc(r,0));for(int k=0;k<r;k++){V[k][k]=1;Vc y(n,0);y[k]=y[k+1]=1;auto z=run(w,y,m);auto a=reg(z,m);if(a[n]){puts("NOTW");exit(1);}for(int j=0;j<r;j++)A[j][k]=md(a[j+1]-(j==k),m);}
  auto val=[&](ll a){a=md(a,m);if(!a)return 8;int v=0;while(a%3==0)a/=3,v++;return v;};Sm S;
  for(int s=0;s<r;s++){int bi=s,bj=s,bv=99;for(int i=s;i<r;i++)for(int j=s;j<r;j++){int v=val(A[i][j]);if(v<bv)bv=v,bi=i,bj=j;}S.e.push_back(bv);if(bv==8)continue;swap(A[s],A[bi]);for(auto&R:A)swap(R[s],R[bj]);for(auto&R:V)swap(R[s],R[bj]);
    ll t=1;for(int i=0;i<bv;i++)t*=3;ll u=inv(A[s][s]/t,m);for(int i=s+1;i<r;i++){ll f=A[i][s]/t*u%m;for(int j=s;j<r;j++)A[i][j]=md(A[i][j]-f*A[s][j],m);}
    for(int j=s+1;j<r;j++){ll f=A[s][j]/t*u%m;for(int i=0;i<r;i++)V[i][j]=md(V[i][j]-f*V[i][s],m);for(int i=s;i<r;i++)A[i][j]=md(A[i][j]-f*A[i][s],m);}}
  S.V.assign(r,{});for(int j=0;j<r;j++){Vc a(n+1,0);for(int i=0;i<r;i++)a[i+1]=V[i][j];S.V[j]=fromreg(a,m);}return S;}
inline ll detm(Mx A,ll m){int n=A.size();function<ll(int,int)> f=[&](int r,int mask)->ll{if(r==n)return 1;ll s=0;int sg=1;for(int c=0;c<n;c++)if(!(mask>>c&1)){if(A[r][c])s+=sg*A[r][c]*f(r+1,mask|1<<c)%m;sg=-sg;}return md(s,m);};return f(0,0);}
inline ll detq(Mx A,ll m){ // determinant modulo a power of 3, pivot of least valuation
  int n=A.size();ll d=1;for(int s=0;s<n;s++){int bi=-1,bj=0,bv=99;for(int i=s;i<n;i++)for(int j=s;j<n;j++){ll a=md(A[i][j],m);A[i][j]=a;if(!a)continue;int v=0;while(a%3==0)a/=3,v++;if(v<bv)bv=v,bi=i,bj=j;}if(bi<0)return 0;if(bi!=s){swap(A[s],A[bi]);d=-d;}if(bj!=s){for(auto&R:A)swap(R[s],R[bj]);d=-d;}
    ll t=1;for(int i=0;i<bv;i++)t*=3;d=md(d*A[s][s],m);ll u=inv(A[s][s]/t,m);for(int i=s+1;i<n;i++){ll f=A[i][s]/t*u%m;if(f)for(int j=s;j<n;j++)A[i][j]=md(A[i][j]-f*A[s][j],m);}}return md(d,m);}
// Q(v,v';y,y') straight from the formula in section 0 (region colours for the first pair, colours for the second)
inline ll Q(const W&w,Vc a,Vc b,Vc c,Vc d,ll m){ll s=0;for(int l:w){int r=abs(l);auto p=reg(a,m),q=reg(b,m);ll D1=(p[r-1]-p[r])*(q[r]-q[r+1])-(p[r]-p[r+1])*(q[r-1]-q[r]),D2=c[r-1]*d[r]-c[r]*d[r-1];s=md(s+(l>0?1:-1)*md(D1,m)*md(D2,m),m);act(a,-l,m);act(b,-l,m);act(c,-l,m);act(d,-l,m);}return s;}
// general covector version: covectors are rows, y any vectors of M
inline ll Qg(const W&w,Vc k,Vc g,Vc c,Vc d,ll m){ll s=0;auto R=[&](Vc&v,int l){int i=abs(l)-1;ll a=v[i],b=v[i+1];if(l>0){v[i]=md(2*a+b,m);v[i+1]=md(-a,m);}else{v[i]=md(-b,m);v[i+1]=md(a+2*b,m);}};
  for(int l:w){int r=abs(l);ll D1=k[r-1]*g[r]-k[r]*g[r-1],D2=c[r-1]*d[r]-c[r]*d[r-1];s=md(s+(l>0?1:-1)*md(D1,m)*md(D2,m),m);R(k,l);R(g,l);act(c,-l,m);act(d,-l,m);}return s;}
inline Vc cov(const Vc&k,ll m){int n=k.size();auto a=reg(k,m);Vc r(n);for(int j=1;j<=n;j++)r[j-1]=md(a[j-1]-a[j],m);return r;} // <k,.>
mt19937_64 rng; inline int Rn(int k){return rng()%k;}
// D from a bordered determinant: det[[N,U],[Psi,0]] = D det(kappa_j(u_i)) det(psi_i(y_j)) for even rank r
inline ll Dof(const W&w,int n,const vector<Vc>&K,ll m){int r=K.size();Mx N(n-1,Vc(n-1));for(int j=1;j<n;j++){Vc y(n,0);y[j]=1;auto z=run(w,y,m);for(int i=1;i<n;i++)N[i-1][j-1]=md((i==j)-z[i],m);}
  vector<Vc> kap,ys;for(auto&k:K){auto c=cov(k,m);ll c1=c[0];for(int j=0;j<n;j++)c[j]=md(c[j]-(j%2?-1:1)*c1,m);kap.push_back(c);Vc y=k;for(auto&a:y)a=md(a-k[0],m);ys.push_back(y);}
  for(;;){Mx U(r,Vc(n,0)),S(r,Vc(n,0));for(auto&u:U)for(int j=1;j<n;j++)u[j]=Rn(m);for(auto&u:S)for(int j=1;j<n;j++)u[j]=Rn(m);Mx a(r,Vc(r)),b(r,Vc(r));for(int i=0;i<r;i++)for(int j=0;j<r;j++){ll s=0,t=0;for(int q=0;q<n;q++)s+=kap[j][q]*U[i][q]%m,t+=S[i][q]*ys[j][q]%m;a[i][j]=s%m;b[i][j]=t%m;}
    ll da=detm(a,m),db=detm(b,m);if(da%3==0||db%3==0)continue;Mx B(n-1+r,Vc(n-1+r,0));for(int i=0;i<n-1;i++)for(int j=0;j<n-1;j++)B[i][j]=N[i][j];for(int i=0;i<r;i++)for(int j=0;j<n-1;j++)B[j][n-1+i]=U[i][j+1],B[n-1+i][j]=S[i][j+1];
    return md(detq(B,m)*inv(da*db%m,m),m);}}
inline W inv(W w){reverse(w.begin(),w.end());for(int&l:w)l=-l;return w;} inline void app(W&a,const W&b){a.insert(a.end(),b.begin(),b.end());}
inline W rw(int n,int len){W w;while(len--)w.push_back((Rn(2)?1:-1)*(1+Rn(n-1)));return w;}
inline W conj(const W&g,const W&w){W r=g;app(r,w);app(r,inv(g));return r;}
inline W cc(int s){W w;for(int i=0;i<10;i++)for(int j=1;j<=4;j++)w.push_back(j+s);return w;}
struct Tally{map<string,array<ll,2>> T;int shown=0;void ck(const string&s,bool ok,const W&w,int n){auto&t=T[s];t[0]++;if(!ok){t[1]++;if(shown++<10){printf("FAIL %s n=%d :",s.c_str(),n);for(int l:w)printf(" %d",l);puts("");}}}void print(){ll f=0;for(auto&t:T){printf("  %-58s %9lld  failures %lld\n",t.first.c_str(),t.second[0],t.second[1]);f+=t.second[1];}printf("TOTAL FAILURES %lld\n",f);}};
