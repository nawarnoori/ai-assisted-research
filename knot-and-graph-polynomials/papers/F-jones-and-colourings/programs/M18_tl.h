// Temperley-Lieb module on planar matchings, written for the referee report M18.
// Basis D~ = (-s)^f(D) D.  h_i D~ = x D~ if (i,i+1) is an arc of D, else D'~ (f(D)=0) or t D'~ (f(D)=1).
// Coefficients: Z/729[x]/(x^6), x=t+1.  rho(sigma_i)=1-h_i, rho(sigma_i^-1)=1-t^-1 h_i.
// A word is a vector of letters in the order in which they are APPLIED; letter 1000+i means h_i (turn-back).
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> Word; typedef vector<int> Match; // 1-based partner array
static const int KK=6, MOD=729;
struct TL{
  int m,n; vector<vector<unsigned char>> mt; vector<vector<int>> act; vector<char> f; unordered_map<string,int> id;
  static void gen(int lo,int hi,vector<unsigned char>&p,vector<pair<int,int>> todo,vector<vector<unsigned char>>&out){
    if(lo>hi){ if(todo.empty()){out.push_back(p);return;} auto q=todo.back();todo.pop_back();gen(q.first,q.second,p,todo,out);return;}
    for(int k=lo+1;k<=hi;k+=2){p[lo]=k;p[k]=lo;auto t2=todo;t2.push_back({k+1,hi});gen(lo+1,k-1,p,t2,out);} }
  TL(int m_):m(m_),n(2*m_){
    vector<unsigned char>p(n+1,0); gen(1,n,p,{},mt); int C=mt.size(); f.resize(C); id.reserve(2*C);
    for(int d=0;d<C;d++){id[string(mt[d].begin(),mt[d].end())]=d;int s=0;for(int a=1;a<=n;a++)if(mt[d][a]>a)s+=(mt[d][a]-a-1)/2;f[d]=s&1;}
    act.assign(n,vector<int>(C));
    #pragma omp parallel for num_threads(8)
    for(int i=1;i<n;i++)for(int d=0;d<C;d++){auto q=mt[d];if(q[i]==i+1){act[i][d]=-1;continue;}int a=q[i],b=q[i+1];q[a]=b;q[b]=a;q[i]=i+1;q[i+1]=i;act[i][d]=id.at(string(q.begin(),q.end()));}
  }
  int size()const{return mt.size();}
  int index(const Match&q)const{vector<unsigned char>p(q.begin(),q.end());return id.at(string(p.begin(),p.end()));}
};
inline int md(long a,int M=MOD){a%=M;return a<0?a+M:a;}
typedef vector<int> Vec; // size C*KK
inline void apply(const TL&T,Vec&v,int l){
  int C=T.size(); static thread_local Vec h; h.assign(v.size(),0);
  bool turn=l>=1000; int i=turn?l-1000:abs(l); const int*A=T.act[i].data();
  for(int d=0;d<C;d++){const int*p=&v[d*KK];bool z=true;for(int k=0;k<KK;k++)if(p[k]){z=false;break;}if(z)continue;
    int e=A[d];if(e<0){int*o=&h[d*KK];for(int k=1;k<KK;k++)o[k]+=p[k-1];}
    else{int*o=&h[e*KK];if(!T.f[d])for(int k=0;k<KK;k++)o[k]+=p[k];else{o[0]-=p[0];for(int k=1;k<KK;k++)o[k]+=p[k-1]-p[k];}}}
  if(turn){for(size_t k=0;k<v.size();k++)v[k]=md(h[k]);return;}
  if(l<0)for(int d=0;d<C;d++){long s=0;for(int k=0;k<KK;k++){s-=h[d*KK+k];h[d*KK+k]=md(s);}}
  for(size_t k=0;k<v.size();k++){int a=(v[k]-h[k])%MOD;v[k]=a<0?a+MOD:a;}
}
template<class A,class B>int circles(const A&q,const B&u,int n){vector<char>s(n+1,0);int c=0;for(int a=1;a<=n;a++)if(!s[a]){c++;int b=a;do{s[b]=1;b=q[b];s[b]=1;b=u[b];}while(b!=a);}return c;}
typedef array<int,KK> Pol;
inline Pol mult(Pol p,int k){ // times t^k
  for(;k>0;k--){for(int j=KK-1;j>=0;j--)p[j]=md((j?p[j-1]:0)-p[j]);}
  for(;k<0;k++){long s=0;for(int j=0;j<KK;j++){s-=p[j];p[j]=md(s);}}return p;}
inline Pol pairing(const TL&T,const Match&Q,const Vec&v){
  Pol r{};r.fill(0);int par=-1;
  for(int d=0;d<T.size();d++){int c=circles(Q,T.mt[d],T.n);int e=T.f[d]-c+1;int pr=((e%2)+2)%2;if(par<0)par=pr;if(par!=pr){puts("PARITY");exit(1);}
    if(c-1>=KK)continue;Pol a;for(int k=0;k<KK;k++)a[k]=k>=c-1?v[d*KK+k-c+1]:0;a=mult(a,(e-par)/2);for(int k=0;k<KK;k++)r[k]=md(r[k]+a[k]);}
  return r;}
inline Pol evalLink(const TL&T,const Match&Q,const Word&w,const Match&u){Vec v(T.size()*KK,0);v[T.index(u)*KK]=1;for(int l:w)apply(T,v,l);return pairing(T,Q,v);}
// colours
typedef vector<int> Col; // 1-based, mod 3
inline void colAct(Col&y,int l){int i=abs(l);int a=y[i],b=y[i+1];if(l>0){y[i]=(2*a-b+3)%3;y[i+1]=a;}else{y[i]=b;y[i+1]=(2*b-a+3)%3;}}
inline int rankOf(vector<Col> M,vector<Col>*basis=nullptr){int r=0;if(M.empty())return 0;int n=M[0].size();for(int c=0;c<n&&r<(int)M.size();c++){int p=-1;for(size_t i=r;i<M.size();i++)if(M[i][c]){p=i;break;}if(p<0)continue;swap(M[p],M[r]);if(M[r][c]==2)for(int&x:M[r])x=x*2%3;for(size_t i=0;i<M.size();i++)if((int)i!=r&&M[i][c]){int g=M[i][c];for(int k=0;k<n;k++)M[i][k]=(M[i][k]+(3-g)*M[r][k])%3;}r++;}if(basis)basis->assign(M.begin(),M.begin()+r);return r;}
// subspace of span(S) on which the linear form (value at a)-(value at b) vanishes
inline vector<Col> cut(vector<Col> S,int a,int b){int p=-1;for(size_t i=0;i<S.size();i++)if((S[i][a]-S[i][b])%3){p=i;break;}if(p<0)return S;Col q=S[p];int g=(q[a]-q[b]+3)%3;S.erase(S.begin()+p);for(auto&y:S){int e=(y[a]-y[b]+3)%3;int c=e*g%3;for(size_t k=0;k<y.size();k++)y[k]=(y[k]+(3-c)*q[k])%3;}return S;}
inline vector<Col> lam(const Match&u){int n=u.size()-1;vector<Col>S;for(int a=1;a<=n;a++)if(u[a]>a){Col y(n+1,0);y[a]=y[u[a]]=1;S.push_back(y);}return S;}
inline int dOf(const Match&Q,const Word&w,const Match&u){int n=u.size()-1;auto S=lam(u);int lost=0;
  for(int l:w){if(l<1000){for(auto&y:S)colAct(y,l);}else{int i=l-1000;S=cut(S,i,i+1);for(auto&y:S)y[i]=y[i+1]=0;Col z(n+1,0);z[i]=z[i+1]=1;int before=S.size();S.push_back(z);vector<Col>B;int r=rankOf(S,&B);lost+=before+1-r;S=B;}}
  for(int a=1;a<=n;a++)if(Q[a]>a)S=cut(S,a,Q[a]);return lost+(int)S.size()-1;}
// rho = (c2/3)/(c4-c2/3); 9 means V not in J_4
inline int rhoOf(const Pol&p){if(p[0]%9||p[1]%9||p[2]%3||p[3]%3)return 9;int b=(p[2]/3)%3,a=(p[4]-b+3)%3;if(!a)return 8;return b*a%3;}
inline Match matchOf(vector<pair<int,int>> a){Match q(2*a.size()+1,0);for(auto&p:a){q[p.first]=p.second;q[p.second]=p.first;}return q;}
inline Match u0(int m){vector<pair<int,int>>a;for(int i=1;i<=m;i++)a.push_back({2*i-1,2*i});return matchOf(a);}
inline Match nested(int n){vector<pair<int,int>>a;for(int i=1;i<=n;i++)a.push_back({i,2*n+1-i});return matchOf(a);}
inline Match Qd(int m,int d){int k=m-d;vector<pair<int,int>>a;a.push_back({1,2*k});for(int i=1;i<k;i++)a.push_back({2*i,2*i+1});for(int i=k+1;i<=m;i++)a.push_back({2*i-1,2*i});return matchOf(a);}
inline Word inv(const Word&w){Word r(w.rbegin(),w.rend());for(int&l:r)l=-l;return r;}
inline void add(Word&a,const Word&b){a.insert(a.end(),b.begin(),b.end());}
inline Word cw(){Word w;for(int r=0;r<10;r++)for(int i=4;i>=1;i--)w.push_back(i);return w;} // (s1s2s3s4)^10, last letter applied first
inline Word conj(const Word&a,const Word&g){Word w=inv(a);add(w,g);add(w,a);return w;} // braid a g a^-1 : apply a^-1 first
inline Word freeRed(const Word&w){Word r;for(int l:w){if(!r.empty()&&r.back()==-l)r.pop_back();else r.push_back(l);}return r;}
// form omega with omega(y,b_i)=y_i-y_{i+1}; b-coordinates of i in W'
inline int omegaW(const Col&y,const Col&z){ // z in W'
  int n=y.size()-1;int c=0,r=0;for(int i=1;i<n;i++){c=((z[i]-c)%3+3)%3;r=(r+c*(y[i]-y[i+1]+3))%3;}return r;}
inline int det4(int M[4][4]){int p[4]={0,1,2,3},s=0;do{int inv=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)inv+=p[i]>p[j];int x=1;for(int i=0;i<4;i++)x*=M[i][p[i]];s+=(inv&1)?-x:x;}while(next_permutation(p,p+4));return((s%3)+3)%3;}
// ell(alpha c alpha^-1) for the layout with common space I (basis mod v)
inline int ellOf(const Word&alpha,const vector<Col>&I,int n){int M[4][4];for(int a=1;a<=4;a++){Col y(n+1,0);y[a]=y[a+1]=1;for(int l:alpha)colAct(y,l);for(int b=0;b<4;b++)M[a-1][b]=omegaW(y,I[b]);}return det4(M);}
inline vector<Col> commonBasis(const Match&Q,const Match&u){int n=u.size()-1;auto S=lam(u);for(int a=1;a<=n;a++)if(Q[a]>a)S=cut(S,a,Q[a]);vector<Col> I;Col v(n+1,1);v[0]=0;vector<Col>B={v};for(auto&y:S){B.push_back(y);if(rankOf(B)==(int)B.size())I.push_back(y);else B.pop_back();}return I;}
