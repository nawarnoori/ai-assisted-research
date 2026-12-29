// reads "family m d rho Q.. u.. w word" (closed braids) or "braid-of-plat id n rho word"; computes d and lambda by the H2 routines, optionally V too
#include "H2_core.h"
int main(int c,char**a){int vmax=c>1?atoi(a[1]):0;map<string,array<ll,8>> T;string line;ll fail=0;while(getline(cin,line)){stringstream s(line);string f;int m,d,rho;s>>f>>m>>d>>rho;string t;while(s>>t&&t!="w");W w;int l;while(s>>l)w.push_back(l);
   int n=m;if(n%2==0){w.push_back(n);n++;}auto S=smith(w,n);vector<Vc>K;for(int j=0;j<n-1;j++)if(S.e[j]>0){Vc v=S.V[j];for(auto&x:v)x%=3;K.push_back(v);}
   auto&t2=T[f+" "+to_string(m)];t2[0]++;bool bad=false;if((int)K.size()!=d||d!=4)bad=true;else{int lam=Q(w,K[0],K[1],K[2],K[3],3);if((rho+lam*lam+30)%3)bad=true;t2[1+(lam!=0)]++;
     if(n<=vmax){P p=evalV(w,n);int be=p[2]/3%3,al=md(p[4]-be,3);t2[3]++;if(!al||(al*be-rho)%3)bad=true;if(md(al-Dof(w,n,K,3),3))bad=true;}}
   if(bad){t2[4]++;if(fail++<10)puts(("FAIL "+line).c_str());}}
  for(auto&t:T)printf("%-14s links %7lld  lambda=0 %7lld  lambda=+-1 %7lld  own V and alpha=D checked %7lld  failures %lld\n",t.first.c_str(),t.second[0],t.second[1],t.second[2],t.second[3],t.second[4]);printf("TOTAL FAILURES %lld\n",fail);}
