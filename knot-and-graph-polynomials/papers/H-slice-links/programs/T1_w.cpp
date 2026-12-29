// Exact signed values W(-1) for a link and its sublinks, where W = V_L / V(trivial link with the same number of components).
// Input line: tag, then events "u i" (minimum), "n i" (maximum), "+ i"/"- i" (crossing of places i,i+1; "+": the strand
// from lower left to upper right is above).  The Kauffman bracket is computed at A = z(1+y), z^4=-1, modulo a prime p = 1 mod 8
// near 2^61, as a power series in y.  W = (-A^3)^(-writhe) <L> / delta^mu, and W(-1) is its constant term.
// If the series starts below y^mu, W has a pole at t=-1 and the program prints "pole".
// Output: tag mu states ; for every subset of components of size <= smax and for the full set: "ijk:value".
#include <bits/stdc++.h>
#include <cassert>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 W;
const int K=10; u p; typedef array<u,K> S; typedef vector<pair<char,int>> Ev;
u mu(u a,u b){return (W)a*b%p;} u ad(u a,u b){u r=a+b;return r>=p?r-p:r;}
u pw(u b,u e){u r=1;while(e){if(e&1)r=mu(r,b);b=mu(b,b);e>>=1;}return r;}
bool prime(u n){for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%a==0)return n==a;}u d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 p=n;for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){u x=pw(a,d);if(x==1||x==n-1)continue;bool c=true;for(int i=1;i<s&&c;i++){x=mu(x,x);if(x==n-1)c=false;}if(c)return false;}return true;}
S mul(const S&a,const S&b,int N){S r{};for(int i=0;i<N;i++)if(a[i])for(int j=0;i+j<N;j++)r[i+j]=ad(r[i+j],mu(a[i],b[j]));return r;}
S add(const S&a,const S&b){S r;for(int i=0;i<K;i++)r[i]=ad(a[i],b[i]);return r;}
typedef unordered_map<string,S> M;
void put(M&m,const string&k,const S&v){auto it=m.find(k);if(it==m.end())m.emplace(k,v);else it->second=add(it->second,v);}
string cup(const string&s,int i){string r;for(char c:s)r+=(char)(c>=i?c+2:c);r.insert(i,string{(char)(i+1),(char)i});return r;}
string cap(string s,int i,bool&loop){loop=false;if(s[i]==i+1)loop=true;else{int a=s[i],b=s[i+1];s[a]=b;s[b]=a;}s.erase(i,2);for(char&c:s)if(c>i)c-=2;return s;}
S A,B,de; size_t mx;
struct Str{int m; vector<vector<int>> lev; vector<int> comp; vector<array<int,3>> cr; }; // cr: comp, comp, sign
Str structure(const Ev&ev){ // pieces of strand, components, orientations, crossing signs
  vector<vector<pair<int,int>>> adj; vector<int> st; Str r; vector<array<int,4>> X; auto nw=[&]{adj.push_back({});return (int)adj.size()-1;};
  auto jn=[&](int a,int b,int s){adj[a].push_back({b,s});adj[b].push_back({a,s});};
  for(auto&e:ev){int i=e.second;r.lev.push_back(st);
    if(e.first=='u'){int a=nw(),b=nw();jn(a,b,-1);st.insert(st.begin()+i,{a,b});}
    else if(e.first=='n'){jn(st[i],st[i+1],-1);st.erase(st.begin()+i,st.begin()+i+2);}
    else{int a=st[i],b=st[i+1],c=nw(),d=nw();jn(a,d,1);jn(b,c,1);X.push_back({a,b,e.first=='+'?1:-1,0});st[i]=c;st[i+1]=d;}}
  assert(st.empty()); int n=adj.size(); r.comp.assign(n,-1); vector<int> up(n,0); r.m=0;
  for(int a=0;a<n;a++)if(r.comp[a]<0){vector<int>q{a};r.comp[a]=r.m;up[a]=1;while(q.size()){int c=q.back();q.pop_back();for(auto&x:adj[c]){
     if(r.comp[x.first]<0){r.comp[x.first]=r.m;up[x.first]=up[c]*x.second;q.push_back(x.first);}else assert(up[x.first]==up[c]*x.second);}}r.m++;}
  for(auto&x:X)r.cr.push_back({r.comp[x[0]],r.comp[x[1]],x[2]*up[x[0]]*up[x[1]]});
  return r;}
Ev sub(const Ev&ev,const Str&s,unsigned mask){Ev r;for(size_t k=0;k<ev.size();k++){int i=ev[k].second;const vector<int>&l=ev[k].first=='u'?(k+1<ev.size()?s.lev[k+1]:s.lev[k]):s.lev[k];
   auto in=[&](int j){return (mask>>s.comp[l[j]])&1;}; int q=0;for(int j=0;j<i;j++)q+=in(j); if(in(i)&&in(i+1))r.push_back({ev[k].first,q});}return r;}
bool value(const Ev&ev,int m,int wr,long long&out,int&ord){int N=min(K,m+1);M cur;S one{};one[0]=1;cur[""]=one;
  for(auto&e:ev){int i=e.second;M r;r.reserve(cur.size()*2);for(auto&kv:cur){const string&s=kv.first;bool l;
    if(e.first=='u')put(r,cup(s,i),kv.second);
    else if(e.first=='n'){string t=cap(s,i,l);put(r,t,l?mul(kv.second,de,N):kv.second);}
    else{const S&a=e.first=='+'?A:B,&b=e.first=='+'?B:A;put(r,s,mul(kv.second,a,N));string t=cap(s,i,l);S v=mul(kv.second,b,N);if(l)v=mul(v,de,N);put(r,cup(t,i),v);}}
   cur.swap(r);mx=max(mx,cur.size());}
  S v=cur[""]; ord=0;while(ord<N&&!v[ord])ord++; if(ord<m)return false;
  u z=A[0],f=pw(p-pw(z,3),((-wr)%8+8)%8); u c=mu(mu(v[m],f),pw(pw(de[1],m),p-2)); out=c>p/2?(long long)c-(long long)p:(long long)c; return true;}
int main(int argc,char**argv){int smax=argc>1?atoi(argv[1]):3;p=(1ULL<<61)+1;while(!prime(p))p+=8;
 u g=2;while(pw(g,(p-1)/2)!=p-1)g++;u z=pw(g,(p-1)/8);A=S{};B=S{};A[0]=z;A[1]=z;u zi=pw(z,p-2);for(int i=0;i<K;i++)B[i]=i&1?p-zi:zi;
 de=add(mul(A,A,K),mul(B,B,K));for(u&c:de)c=c?p-c:0;
 string line;while(getline(cin,line)){istringstream is(line);string tag,e;if(!(is>>tag))continue;int i;Ev ev;while(is>>e>>i)ev.push_back({e[0],i});
  Str s=structure(ev);mx=0;ostringstream o;bool lk=true;vector<vector<int>>L(s.m,vector<int>(s.m));for(auto&c:s.cr){L[c[0]][c[1]]+=c[2];if(c[0]!=c[1])L[c[1]][c[0]]+=c[2];}
  for(int a=0;a<s.m;a++)for(int b=0;b<a;b++)if(L[a][b])lk=false;
  for(unsigned mask=1;mask<(1u<<s.m);mask++){int c=__builtin_popcount(mask);if(c>smax&&c<s.m)continue;int wr=0;for(auto&x:s.cr)if((mask>>x[0]&1)&&(mask>>x[1]&1))wr+=x[2];
   long long v;int od;bool ok=value(sub(ev,s,mask),c,wr,v,od);o<<" ";for(int a=0;a<s.m;a++)if(mask>>a&1)o<<a;if(ok)o<<":"<<v;else o<<":pole"<<c-od;}
  cout<<tag<<" mu "<<s.m<<" cr "<<s.cr.size()<<" states "<<mx<<" lk0 "<<lk<<" |"<<o.str()<<endl;}}
