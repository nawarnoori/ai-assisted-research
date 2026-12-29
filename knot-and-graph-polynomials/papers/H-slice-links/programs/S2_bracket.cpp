// Referee's program: order at t=-1 of the Jones polynomial from the Kauffman bracket.
// Input line: tag then events; "u i" cup at i, "n i" cap at i, "+ i"/"- i" crossing of the strands i,i+1 (0-based),
// "+": the strand from lower left to upper right is over.  State: crossingless matchings of the current top points.
// A = z(1+y), z^4=-1, modulo a prime p = 1 mod 8, power series in y up to y^K.  t=A^-4, so ord_y = ord_{t+1}.
// The bracket of a closed diagram is delta times a unit times V, and delta has order 1; printed order = ord(bracket)-1.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 W;
const int K=12; u p; typedef array<u,K> S;
u mu(u a,u b){return (W)a*b%p;} u ad(u a,u b){u r=a+b;return r>=p?r-p:r;}
u pw(u b,u e){u r=1;while(e){if(e&1)r=mu(r,b);b=mu(b,b);e>>=1;}return r;}
bool prime(u n){for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%a==0)return n==a;}u d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 p=n;for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){u x=pw(a,d);if(x==1||x==n-1)continue;bool c=true;for(int i=1;i<s&&c;i++){x=mu(x,x);if(x==n-1)c=false;}if(c)return false;}return true;}
S mul(const S&a,const S&b){S r{};for(int i=0;i<K;i++)if(a[i])for(int j=0;i+j<K;j++)r[i+j]=ad(r[i+j],mu(a[i],b[j]));return r;}
S add(const S&a,const S&b){S r;for(int i=0;i<K;i++)r[i]=ad(a[i],b[i]);return r;}
typedef unordered_map<string,S> M;
void put(M&m,const string&k,const S&v){auto it=m.find(k);if(it==m.end())m.emplace(k,v);else it->second=add(it->second,v);}
string cup(const string&s,int i){string r;for(char c:s)r+=(char)(c>=i?c+2:c);r.insert(i,string{(char)(i+1),(char)i});return r;}
string cap(string s,int i,bool&loop){loop=false;if(s[i]==i+1)loop=true;else{int a=s[i],b=s[i+1];s[a]=b;s[b]=a;}s.erase(i,2);for(char&c:s)if(c>i)c-=2;return s;}
int main(){p=(1ULL<<61)+1;while(!prime(p))p+=8;
 u g=2;while(pw(g,(p-1)/2)!=p-1)g++;u z=pw(g,(p-1)/8);
 S A{},B{};A[0]=z;A[1]=z;u zi=pw(z,p-2);for(int i=0;i<K;i++)B[i]=i&1?p-zi:zi; // inverse of z(1+y)
 S de=add(mul(A,A),mul(B,B));for(u&c:de)c=c?p-c:0;
 string line;while(getline(cin,line)){istringstream is(line);string tag,e;if(!(is>>tag))continue;int i;M m;S one{};one[0]=1;m[""]=one;size_t mx=0;
  while(is>>e>>i){M r;for(auto&kv:m){const string&s=kv.first;bool l;
    if(e=="u")put(r,cup(s,i),kv.second);
    else if(e=="n"){string t=cap(s,i,l);put(r,t,l?mul(kv.second,de):kv.second);}
    else{const S&a=e=="+"?A:B,&b=e=="+"?B:A;put(r,s,mul(kv.second,a));string t=cap(s,i,l);S v=mul(kv.second,b);if(l)v=mul(v,de);put(r,cup(t,i),v);}}
   m.swap(r);mx=max(mx,m.size());}
  if(m.size()!=1||!m.count("")){cout<<tag<<" ERROR\n";continue;}
  S v=m[""];int o=0;while(o<K&&!v[o])o++;cout<<tag<<" order "<<o-1<<" states "<<mx<<endl;}}
