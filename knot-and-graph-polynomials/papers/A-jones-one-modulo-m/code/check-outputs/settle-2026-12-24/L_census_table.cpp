// Paper A uses this for a referee's recount of the table of counts from the Dartmouth tables. How to run it: see README.md of the paper folder.
// Referee L. Reads lines "name,polynomial in x" (t = x^2) of the Dartmouth tables from standard input.
// Counts the knots by g = gcd of the coefficients of V-1, and, for every m >= 2, the knots with
// V = t^k modulo m for some k != 0. Writes the lines with g >= 3 or a single power k != 0 with m != 2 to argv[1].
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <string>
#include <vector>
int main(int c, char**v){
  FILE*o=fopen(v[1],"w"); char*line=nullptr; size_t cap=0; ssize_t n; long lines=0,bad=0,one=0;
  std::map<long,long> byg; std::map<std::pair<long,long>,long> pw;
  while((n=getline(&line,&cap,stdin))>0){
    char*p=line; while(*p&&*p!=',')p++; if(!*p){bad++;continue;} p++; lines++;
    int e[256],k=0; long a[256]; bool ok=true;
    while(*p&&*p!='\n'&&*p!='\r'){
      long s=1; if(*p=='-'){s=-1;p++;} else if(*p=='+')p++;
      long q=1; if(*p>='0'&&*p<='9') q=strtol(p,&p,10);
      int x=0; if(*p=='x'){ p++; x=1; if(*p=='^'){p++; x=strtol(p,&p,10);} }
      else if(*p&&*p!='+'&&*p!='-'&&*p!='\n'&&*p!='\r'){ok=false;break;}
      if(k>=256||(x&1)){ok=false;break;} e[k]=x/2; a[k++]=s*q;
    }
    long sum=0; for(int i=0;i<k;i++)sum+=a[i];
    if(!ok||sum!=1){bad++;continue;}           // V(1) = 1 is also a test of the parser
    bool write=false; long g=0; bool zero=false;
    for(int i=0;i<k;i++){ if(e[i]==0){zero=true; g=std::gcd(g,a[i]-1);} else g=std::gcd(g,a[i]); }
    if(!zero) g=1;
    if(g==0) one++; else {byg[g]++; if(g>=3)write=true;}
    int odd=0; 
    for(int i=0;i<k;i++) if(e[i]!=0){ long d=0; for(int j=0;j<k&&d!=1;j++) d=std::gcd(d,j==i?a[j]-1:a[j]);
      if(d>1){pw[{d,e[i]}]++; if(d>2)write=true;} }
    if(write) fputs(line,o);
  }
  printf("lines %ld, not read %ld, V=1: %ld;",lines,bad,one);
  for(auto&x:byg) if(x.first>1) printf(" g=%ld: %ld",x.first,x.second);
  for(auto&x:pw) printf(" | V=t^%ld mod %ld: %ld",x.first.second,x.first.first,x.second);
  puts(""); fclose(o);
}
