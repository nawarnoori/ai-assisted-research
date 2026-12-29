// Second program for Remark 5.8 of the paper, written separately from census.rs. Build: g++ -O2 -o recount recount.cpp
// Run: ./recount LABEL < TABLE. It counts knots by d in a table of Jones polynomials read from standard input, and for
// d >= 4 the level and rho.  Line formats: CODE,polynomial in x with x^2 = t   or   NAME,a,b|coefficients in t.
// At t = e^(i pi/3) a term c t^e contributes c times the 6th root of unity number e; the value is a + b t and
// a^2 + ab + b^2 must be 3^d.  For d >= 4: c_0..c_6 = Taylor coefficients at t = -1 of t^(-m) V, m the lowest power.
#include <bits/stdc++.h>
using namespace std; typedef long long L; typedef __int128 I;
static int v3(I x){if(!x)return 99;int v=0;while(x%3==0){x/=3;v++;}return v;}
int main(int argc,char**argv){static char buf[1<<20];map<string,L> C;L knots=0,skipped=0,bad=0;const int RA[6]={1,0,-1,-1,0,1},RB[6]={0,1,1,0,-1,-1};
 setvbuf(stdin,nullptr,_IOFBF,1<<22);L D[20]={0};
 while(fgets(buf,sizeof buf,stdin)){char*p=strchr(buf,',');if(!p){skipped++;continue;}p++;static int ex[400];static L co[400];int n=0;char*bar=strchr(p,'|');
  if(bar){char*q=bar;while(q>p&&q[-1]!=',')q--;int m=atoi(q);char*s=bar+1;while(true){char*e;L c=strtoll(s,&e,10);if(e==s)break;if(c){ex[n]=m;co[n++]=c;}m++;s=e;}}
  else{char*s=p;bool ok=true;while(*s&&*s!='\n'&&*s!='\r'){L sg=1;if(*s=='+')s++;else if(*s=='-'){sg=-1;s++;}L c=1;if(isdigit(*s))c=strtoll(s,&s,10);if(*s=='*')s++;int e=0;if(*s=='x'){s++;e=1;if(*s=='^'){s++;e=strtol(s,&s,10);}}else if(!isdigit(s[-1])){ok=false;break;}if(e&1){ok=false;break;}ex[n]=e/2;co[n++]=sg*c;}if(!ok||!n){skipped++;continue;}}
  if(!n){skipped++;continue;}
  knots++;L a=0,b=0,one=0;for(int i=0;i<n;i++){int r=((ex[i]%6)+6)%6;a+=co[i]*RA[r];b+=co[i]*RB[r];one+=co[i];}
  L N=a*a+a*b+b*b;int d=0;while(N&&N%3==0){N/=3;d++;}if(N!=1||one!=1){bad++;if(bad<4)fprintf(stderr,"bad line %s",buf);continue;}D[d]++;
  if(d>=4){int m=ex[0];for(int i=0;i<n;i++)m=min(m,ex[i]);I c[7]={0};for(int i=0;i<n;i++){int e=ex[i]-m;I bi=1;for(int j=0;j<=6&&j<=e;j++){c[j]+=bi*co[i]*((e-j)%2?-1:1);bi=bi*(e-j)/(j+1);}}
   int lev=7;for(int j=0;j<7;j++)lev=min(lev,j+2*v3(c[j]));C["d="+to_string(d)+" level(<=7)="+to_string(lev)]++;
   if(v3(c[1])<d-1)C["c_1 VIOLATION"]++;
   if(d==4){int u=(int)((c[2]/3%3+3)%3),w=(int)((c[4]%3+3)%3),al=(w-u+3)%3;C["d=4 rho="+(al==0?string("BAD"):to_string(u*al%3))]++;}}}
 printf("%s: knots %lld, bad %lld, lines without a polynomial %lld; d = 0..7:",argv[1],knots,bad,skipped);for(int i=0;i<8;i++)printf(" %lld",D[i]);puts("");for(auto&x:C)printf("   %s: %lld\n",x.first.c_str(),x.second);}
