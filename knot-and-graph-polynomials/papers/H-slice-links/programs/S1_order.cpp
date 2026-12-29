// Input lines: "tag n mu l1 l2 ..." (letters +-i). Output: tag, nullity nu, Alexander nullity (corank at a random t mod P),
// first coefficients c_0..c_{K-1} of V(beta) in x=t+1 (mod P, symmetric), order.
// Uses S_i acting on the exterior algebra: 1->1, e1->(1-t)e1-t e2, e2->-e1, e1e2->e1e2.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef __int128 L;
const long long P=(1LL<<61)-1; const int K=8;
long long md(L a){long long r=a%P;return r<0?r+P:r;}
long long pw(long long b,long long e){long long r=1;while(e){if(e&1)r=md((L)r*b);b=md((L)b*b);e>>=1;}return r;}
typedef array<long long,K> S;
S mulT(const S&a){S r;for(int i=0;i<K;i++)r[i]=md((L)(i?a[i-1]:0)-a[i]);return r;}          // times t=x-1
S divT(const S&a){S r;for(int i=0;i<K;i++){r[i]=md((L)(i?r[i-1]:0)-a[i]);}return r;}         // t r=a: r[i-1]-r[i]=a[i]
S sub(const S&a,const S&b){S r;for(int i=0;i<K;i++)r[i]=md((L)a[i]-b[i]);return r;}
S neg(const S&a){S r;for(int i=0;i<K;i++)r[i]=md(-(L)a[i]);return r;}
int corank(int n,const vector<int>&w,long long t){for(int l:w)if(abs(l)>100)return -1; long long ti=pw(t,P-2);
  vector<vector<long long>>B(n,vector<long long>(n)); 
  for(int c=0;c<n;c++){vector<long long>v(n,0);v[c]=1;
    for(int k=(int)w.size()-1;k>=0;k--){int i=abs(w[k])-1;long long p=v[i],q=v[i+1];
      if(w[k]>0){v[i]=md((L)(1-t)*p-q);v[i+1]=md(-(L)t*p);}
      else{ // inverse of [[1-t,-1],[-t,0]]
        long long a=md(-(L)ti*q); v[i]=a; v[i+1]=md((L)(1-t)*a-p);} }
    for(int r=0;r<n;r++)B[r][c]=v[r];}
  int m=n-1;vector<vector<long long>>N(m,vector<long long>(m));
  for(int r=0;r<m;r++)for(int c=0;c<m;c++)N[r][c]=md((L)(r==c)-B[r+1][c+1]);
  int rk=0;for(int c=0;c<m&&rk<m;c++){int p=rk;while(p<m&&!N[p][c])p++;if(p==m)continue;swap(N[p],N[rk]);long long iv=pw(N[rk][c],P-2);
    for(int r=rk+1;r<m;r++)if(N[r][c]){long long f=md((L)N[r][c]*iv);for(int z=c;z<m;z++)N[r][z]=md(N[r][z]-(L)f*N[rk][z]);}rk++;}
  return m-rk;}
int main(){string line;while(getline(cin,line)){istringstream is(line);string tag;int n,mu;if(!(is>>tag>>n>>mu))continue;vector<int>w;int l;while(is>>l)w.push_back(l);
  S V{};int D=1<<n;
  for(int I=0;I<D;I+=2){ // strand 1 = bit 0 not in I
    vector<S>v(D);v[I][0]=1;int pc=__builtin_popcount(I);
    for(int k=(int)w.size()-1;k>=0;k--){int i=abs(w[k])-1;int code=abs(w[k]);if(code>100){int cl=code/100;i=code%100-1;int b1=1<<i,b2=2<<i;for(int J=0;J<D;J++)if(__builtin_popcount(J)==pc){bool h1=J&b1,h2=J&b2;auto sc=[&](const S&p){return cl==1?sub(mulT(mulT(p)),mulT(p)):sub(divT(p),p);};if(h1==h2){v[J]=sc(v[J]);}else if(h1){int J2=J^b1^b2;S p=v[J],q=v[J2];S wv=sub(mulT(p),neg(q));v[J]=sub(sc(p),neg(wv));v[J2]=sub(sc(q),neg(wv));}}continue;}int b1=1<<i,b2=2<<i;
      for(int J=0;J<D;J++)if((J&b1)&&!(J&b2)&&__builtin_popcount(J)==pc){int J2=J^b1^b2;S p=v[J],q=v[J2];
        if(w[k]>0){S tp=mulT(p);v[J]=sub(sub(p,tp),q);v[J2]=neg(tp);}
        else{S a=neg(divT(q));v[J]=a;v[J2]=sub(sub(a,mulT(a)),p);} } }
    S c=v[I];for(int k=0;k<pc;k++)c=mulT(c);for(int i=0;i<K;i++)V[i]=md((L)V[i]+c[i]); }
  int o=0;while(o<K&&!V[o])o++;
  cout<<tag<<" n="<<n<<" mu="<<mu<<" len="<<w.size()<<" nu="<<corank(n,w,P-1)<<" alex="<<corank(n,w,123456789123457LL)<<" order="<<o<<" c=";
  for(int i=0;i<K;i++)cout<<(V[i]>P/2?V[i]-P:V[i])<<",";cout<<endl;}}
