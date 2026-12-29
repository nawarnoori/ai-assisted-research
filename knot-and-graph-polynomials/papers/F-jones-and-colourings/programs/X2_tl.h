// Jones polynomial of a closed braid as a series in x=t+1, modulo x^D and modulo M (M<2^32).
// Method: the braid is expanded in the diagram basis of the Temperley-Lieb algebra TL_n
// (one vector of length Catalan(n)), then closed by counting loops. No exterior algebra is used.
// Normalisation: h=-s*e, h^2=x h; crossing = 1-h or 1-h/t. A diagram D is rescaled by (-s)^mu(D), mu = parity.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
#include <map>
#include <string>
using namespace std;
typedef uint64_t U; typedef uint32_t u32; typedef vector<int> Word; typedef vector<U> Ser;
struct TL{
  int n,D; U M; vector<u32> key; vector<vector<u32>> to; vector<uint8_t> mu,loops; vector<u32> c;
  static void partners(u32 k,int N,int*p){int st[40],h=0;for(int i=0;i<N;i++){if(k>>i&1)st[h++]=i;else{int j=st[--h];p[i]=j;p[j]=i;}}}
  static u32 enc(const int*p,int N){u32 k=0;for(int i=0;i<N;i++)if(p[i]>i)k|=1u<<i;return k;}
  void gen(u32 k,int i,int h){int N=2*n;if(i==N){key.push_back(k);return;} if(h<N-i)gen(k|1u<<i,i+1,h+1); if(h>0)gen(k,i+1,h-1);}
  TL(int n_,int D_,U M_):n(n_),D(D_),M(M_){
    gen(0,0,0); sort(key.begin(),key.end()); size_t C=key.size(); int N=2*n;
    to.assign(n-1,vector<u32>(C)); loops.resize(C); mu.assign(C,2);
    for(size_t q=0;q<C;q++){ int p[40]; partners(key[q],N,p);
      for(int i=0;i<n-1;i++){ if(p[i]==i+1){to[i][q]=q;continue;} int r[40]; copy(p,p+N,r); int a=p[i],b=p[i+1]; r[a]=b;r[b]=a;r[i]=i+1;r[i+1]=i;
        to[i][q]=lower_bound(key.begin(),key.end(),enc(r,N))-key.begin(); }
      bool seen[40]={0}; int l=0; for(int i=0;i<N;i++)if(!seen[i]){l++;int j=i;do{seen[j]=1;int k=p[j];seen[k]=1;j=N-1-k;}while(j!=i);} loops[q]=l; }
    // parity by search from the identity (top i joined to bottom 2n-1-i)
    vector<u32> st{(u32)idIdx()}; mu[st[0]]=0;
    while(!st.empty()){u32 q=st.back();st.pop_back();for(int i=0;i<n-1;i++){u32 r=to[i][q];if(r==q)continue; if(mu[r]==2){mu[r]=1-mu[q];st.push_back(r);} else if(mu[r]==mu[q]){puts("parity error");exit(1);}}}
  }
  size_t idIdx(){return lower_bound(key.begin(),key.end(),(1u<<n)-1)-key.begin();}
  void act(int g){ int i=abs(g)-1; const auto&T=to[i]; size_t C=key.size(); 
    // coefficient of a looped diagram r: c_r - unit*(x c_r + sum f c_q), unit=1 or 1/t; first collect in place
    vector<u32>&v=c; U M=this->M; int D=this->D;
    if(g>0){ // 1-x on looped diagrams, then subtract
      for(size_t r=0;r<C;r++)if(T[r]==r){u32*a=&v[r*D];for(int k=D-1;k>0;k--){U z=(U)a[k]+M-a[k-1];a[k]=z>=M?z-M:z;}}
      for(size_t q=0;q<C;q++){size_t r=T[q];if(r==q)continue;u32*a=&v[r*D];const u32*b=&v[q*D];
        if(mu[q]==0)for(int k=0;k<D;k++){U z=(U)a[k]+M-b[k];a[k]=z>=M?z-M:z;}
        else{U pr=0;for(int k=0;k<D;k++){U z=(U)a[k]+M-pr+b[k];pr=b[k];if(z>=M)z-=M;if(z>=M)z-=M;a[k]=z;}}}
    }else{ // 1-x/t = 1/t*(t-x) = -1/t on looped diagrams; mu=0: -1/t ; mu=1: -1
      for(size_t r=0;r<C;r++)if(T[r]==r){u32*a=&v[r*D];U s=0;for(int k=0;k<D;k++){s+=a[k];if(s>=M)s-=M;a[k]=s;}}
      for(size_t q=0;q<C;q++){size_t r=T[q];if(r==q)continue;u32*a=&v[r*D];const u32*b=&v[q*D];
        if(mu[q]==0){U s=0;for(int k=0;k<D;k++){s+=b[k];if(s>=M)s-=M;U z=(U)a[k]+s;a[k]=z>=M?z-M:z;}}
        else for(int k=0;k<D;k++){U z=(U)a[k]+M-b[k];a[k]=z>=M?z-M:z;}}
    } }
  Ser close(){ size_t C=key.size(); vector<Ser> by(2*n+2,Ser(D,0)); // by exponent of t
    for(size_t q=0;q<C;q++){int l=loops[q],e=(mu[q]-(l-1)+(n-1)); if(e&1){puts("parity error 2");exit(1);} e/=2; for(int k=0;k+l-1<D;k++){U&z=by[e][k+l-1];z=(z+c[q*D+k])%M;}}
    Ser r(D,0); for(int e=2*n+1;e>=0;e--){Ser z(D);for(int k=0;k<D;k++)z[k]=((k?r[k-1]:0)+M-r[k]+by[e][k])%M;r=z;} return r;}
  Ser jones(const Word&w){c.assign(key.size()*D,0);c[idIdx()*D]=1%M;for(int g:w)act(g);return close();}
};
// matrix of the braid on colours modulo m: first letter acts first; columns = images of basis vectors
static vector<vector<long long>> colour(int n,const Word&w,long long m){vector<vector<long long>>B(n,vector<long long>(n,0));for(int i=0;i<n;i++)B[i][i]=1;
  for(int g:w){int i=abs(g)-1;for(int c=0;c<n;c++){long long a=B[i][c],b=B[i+1][c];if(g>0){B[i][c]=((2*a-b)%m+m)%m;B[i+1][c]=a;}else{B[i][c]=b;B[i+1][c]=((2*b-a)%m+m)%m;}}}return B;}
static int dp(int n,const Word&w,int p){auto B=colour(n,w,p);for(int i=0;i<n;i++)B[i][i]=(B[i][i]+p-1)%p;int rk=0;for(int c=0;c<n;c++){int r=rk;while(r<n&&!B[r][c])r++;if(r==n)continue;swap(B[r],B[rk]);long long iv=1;while(iv*B[rk][c]%p!=1)iv++;for(auto&z:B[rk])z=z*iv%p;for(int q=0;q<n;q++)if(q!=rk&&B[q][c]){long long f=B[q][c];for(int k=0;k<n;k++)B[q][k]=((B[q][k]-f*B[rk][k])%p+p)%p;}rk++;}return n-1-rk;}
static bool trivialColour(int n,const Word&w,long long m){auto B=colour(n,w,m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(B[i][j]!=(i==j))return false;return true;}
static int val(U a,int p,int inf=99){if(!a)return inf;int v=0;while(a%p==0){a/=p;v++;}return v;}
