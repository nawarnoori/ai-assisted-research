// Reads lines "kind m word..." (kind plat: 2m points, caps u0 both sides; braid: closure on m strands; letters in order of application)
// prints c_0..c_5 mod 729 (up to a unit), d and rho.
#include "M18_tl.h"
int main(){map<int,TL*>T;string line;while(getline(cin,line)){stringstream ss(line);string k;int m;ss>>k>>m;Word w;int l;while(ss>>l)w.push_back(l);
  if(!T[m])T[m]=new TL(m);Match u=k=="plat"?u0(m):nested(m);Pol p=evalLink(*T[m],u,w,u);for(int x:p)printf("%d ",x);printf("%d %d\n",dOf(u,w,u),rhoOf(p));}}
