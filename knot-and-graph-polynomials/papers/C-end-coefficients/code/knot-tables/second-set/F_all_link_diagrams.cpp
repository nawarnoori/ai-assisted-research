// Used for: Section sec:computations, tables of knots and links.
// Build and run: see README.md of the folder code.
// ./F_all_link_diagrams NMAX   Every prime connected reduced link drawing with n<=NMAX crossings, from every
// non-separable plane map with n edges (crossings = edges) and every one of the 2^n choices of crossings.
#include "F_common.hpp"
// map: darts 0..2n-1, reverse of d is d^1, s[d]=next dart anticlockwise round its vertex
typedef vector<int> Map;
static string code(const Map&s,const Map&sn,int root){ int N=s.size(); vector<int> id(N,-1),ord; string c; id[root]=0; ord.push_back(root);
  for(size_t i=0;i<ord.size();i++){ int d=ord[i]; for(int e:{sn[d],d^1}){ if(id[e]<0){id[e]=ord.size();ord.push_back(e);} c.push_back((char)id[e]); } } return c; }
static Map inv(const Map&s){Map t(s.size());for(size_t i=0;i<s.size();i++)t[s[i]]=i;return t;}
static string canon(const Map&s,long&aut){ Map t=inv(s); string b; aut=0; for(size_t r=0;r<s.size();r++) for(int m=0;m<2;m++){ string c=code(s,m?t:s,r); if(b.empty()||c<b){b=c;aut=1;} else if(c==b)aut++; } return b; }
static Map decode(const string&c){ int N=c.size()/2; vector<int> nw(N,-1); int k=0; for(int i=0;i<N;i++) if(nw[i]<0){ nw[i]=k++; nw[(int)c[2*i+1]]=k++; } Map s(N); for(int i=0;i<N;i++) s[nw[i]]=nw[(int)c[2*i]]; return s; }
int main(int argc,char**argv){ int NM=atoi(argv[1]); set<string> cur; long au; Map base={2,3,0,1}; // two vertices, two parallel edges
  cur.insert(canon(base,au));
  map<string,long> T; map<array<int,3>,int> mxknot,mxlink; 
  for(int n=2;n<=NM;n++){
    if(n>2){ set<string> nx; for(auto&c:cur){ Map s=decode(c); int N=s.size();
        for(int d=0;d<N;d+=2){ Map t=s; t.resize(N+2); // subdivide edge d: new vertex between; darts d--(d^1) become d--N+1 , N--(d^1)
          int e=d^1; Map ti=inv(s); // vertex end e is taken over by dart N; new vertex holds e and N+1
          t[N]= s[e]==e? N : s[e]; if(s[e]!=e) t[ti[e]]=N; t[e]=N+1; t[N+1]=e; nx.insert(canon(t,au)); }
        // faces: orbit of phi(d)=sinv(d^1); corner of d in its face is between sinv... insert new dart just before d (clockwise side)
        Map si=inv(s); vector<int> vert(N,-1); int nv=0; for(int d=0;d<N;d++) if(vert[d]<0){int e=d;do{vert[e]=nv;e=s[e];}while(e!=d);nv++;}
        // the face to the left of dart d: next dart is si[d^1]; corner at tail of d in that face lies between d and s[d]
        vector<int> seen(N,0); for(int d=0;d<N;d++) if(!seen[d]){ vector<int> f; int e=d; do{seen[e]=1;f.push_back(e);e=si[e^1];}while(e!=d);
          for(size_t i=0;i<f.size();i++)for(size_t j=i+1;j<f.size();j++) if(vert[f[i]]!=vert[f[j]]){ Map t=s; t.resize(N+2); int a=f[i],b=f[j]; t[N]=s[a]; t[a]=N; t[N+1]=s[b]; t[b]=N+1; nx.insert(canon(t,au)); } } }
      cur.swap(nx); }
    long rooted=0,diag=0; map<string,long> C; map<int,int> mk,ml; map<string,string> ex;
    int W=6*n+9, off=3*n+4; // exponents of the bracket (without dividing by loop value once) 
    vector<long> v((size_t)(1<<n)*W);
    for(auto&c:cur){ Map s=decode(c); canon(s,au); rooted+=4*n/au; int N=2*n; Map si=inv(s);
      Diagram D; D.x.resize(n); for(int e=0;e<n;e++){int d=2*e,r=d+1; D.x[e]={si[d],r,si[r],d};} // arcs = corners k(d); slots RB,RT,LT,LB: pairing 0 joins vertices
      D.pa.assign(n,0); D.link(); int comp=D.components();
      // circle numbers of all 2^n states: state H bit e=0 pairing 0
      fill(v.begin(),v.end(),0); vector<int> cnt(1<<n);
      for(int H=0;H<1<<n;H++){ for(int e=0;e<n;e++)D.pa[e]=H>>e&1; int k=0; { static int stampv[16][4]; static int st=0; st++; for(int i=0;i<n;i++)for(int q=0;q<4;q++) if(stampv[i][q]!=st){k++;int a=i,b=q;while(stampv[a][b]!=st){int p=part(D.pa[a],b);stampv[a][b]=stampv[a][p]=st;int na=D.oc[a][p],nb=D.os[a][p];a=na;b=nb;}} }
        cnt[H]=k; long bin=1; int m=k-1; for(int j=0;j<=m;j++){ v[(size_t)H*W+off+2*m-4*j]+= (m&1?-bin:bin); bin=bin*(m-j)/(j+1);} }
      // butterfly: g(s)=sum_H A^{(#agree)-(#differ)} f(H)
      vector<long> p(W),q(W); for(int e=0;e<n;e++)for(int H=0;H<1<<n;H++) if(!(H>>e&1)){ long*a=&v[(size_t)H*W],*b=&v[(size_t)(H|1<<e)*W];
        for(int i=0;i<W;i++){ long a1=i?a[i-1]:0,a2=i+1<W?a[i+1]:0,b1=i?b[i-1]:0,b2=i+1<W?b[i+1]:0; p[i]=a1+b2; q[i]=b1+a2; } copy(p.begin(),p.end(),a); copy(q.begin(),q.end(),b); }
      for(int S=0;S<1<<n;S++){ long*a=&v[(size_t)S*W]; int lo=0,hi=W-1; while(!a[lo])lo++; while(!a[hi])hi--; int span=(hi-lo)/4,d=n-span; long e1=labs(a[lo]),e2=labs(a[hi]); diag++;
        int sA=cnt[S],sB=cnt[((1<<n)-1)^S],g=(n+2-sA-sB)/2; int hiA=n+2*sA-2+off,loB=-n-2*sB+2+off; long ca=hiA<W?a[hiA]:0, cb=loB>=0?a[loB]:0;
        if(hi>hiA||lo<loB) C["FAIL degree bound"]++;
        if(d<=3){ C["c(D)-span<=3"]++; if(e1!=1&&e2!=1){ C["FAIL Theorem A"]++; } if(comp>1) C["  of these with >1 component"]++; if(ca==0&&cb==0&&g==1) C["  of these g=1, both extreme coefficients 0"]++; }
        if(d==4&&e1!=1&&e2!=1) C["c(D)-span=4 with no end +-1"]++;
        if(d==2){ int E=max(e1,e2); if(comp==1) mk[n]=max(mk[n],E); else ml[n]=max(ml[n],E); if(comp==1&&E>max(1,(n-2)/3)) C["FAIL Theorem B knots"]++; if(E>max(1,(n-2)/2)) C["FAIL bound (c-2)/2 links"]++; }
        if(n<=10||d<=3){ for(int e=0;e<n;e++)D.pa[e]=S>>e&1; Side A=D.side(0),B=D.side(1); if(A.circles!=sA||B.circles!=sB) C["FAIL circles"]++;
          auto ta=tab(A.loops),tb=tab(B.loops); long fa=fsum(ta,(1u<<ta.size())-1),fb=fsum(tb,(1u<<tb.size())-1);
          if(((sA-1)&1?-fa:fa)!=ca||((sB-1)&1?-fb:fb)!=cb) C["FAIL Bae-Morton"]++; C["structure checked"]++;
          if(jointrank(A,B)>2*g) C["FAIL joint rank<=2g"]++;
          if(g==2&&(labs(fa)>=2&&!B.loops.empty()||labs(fb)>=2&&!A.loops.empty()||labs(fa)>2||labs(fb)>2)) C["FAIL Lemma 2"]++;
          if(g==2&&(labs(fa)==2||labs(fb)==2)) C["Lemma 2 applies"]++;
          if(g==3&&labs(fa)>1&&labs(fb)>1) C["FAIL genus 3 step"]++;
          if(g==3&&(labs(fa)>1||labs(fb)>1)) C["genus 3 with a large extreme coefficient"]++; } } }
    printf("n=%d maps %zu rooted %ld drawings %ld | largest end at c(D)-span=2: knots %d links %d\n",n,cur.size(),rooted,diag,mk[n],ml[n]); for(auto&k:C) printf("    %s: %ld\n",k.first.c_str(),k.second); fflush(stdout); }
}
