"""Item 1: Lemma A, u in N, the two commutators."""
from R17_lib import *
import itertools
# (a) free group: S1, S2
def fr(w): return tuple(free(list(w)))
def ap(S,w):
    r=[]
    for g in w: r+= S[g] if g>0 else inv(S[-g])
    return fr(r)
S1={1:[1],2:[2,-1]}; S2={1:[2],2:[2,-1,2]}; T1={1:[1],2:[2,1]}; T2={1:[1,-2,1],2:[1]}
print('S1,S2 invertible:',all(ap(S,ap(T,(g,)))==(g,)==ap(T,ap(S,(g,))) for S,T in((S1,T1),(S2,T2)) for g in(1,2)))
print('S1S2S1=S2S1S2:',all(ap(S1,ap(S2,ap(S1,(g,))))==ap(S2,ap(S1,ap(S2,(g,)))) for g in(1,2)))
print('control, S1S2=S2S1:',all(ap(S1,ap(S2,(g,)))==ap(S2,ap(S1,(g,))) for g in(1,2)))
# (b) Artin action of B4 on F4 (faithful): s_i: x_i -> x_i x_{i+1} x_i^-1, x_{i+1} -> x_i
def artin(word):
    im=[(k,) for k in range(1,5)]
    # image of the product: apply letters from the right to the generators
    for g in reversed(word):
        i=abs(g); S={k:[k] for k in range(1,5)}
        if g>0: S[i]=[i,i+1,-i]; S[i+1]=[i]
        else: S[i]=[i+1]; S[i+1]=[-(i+1),i,i+1]
        im=[ap(S,w) for w in im]
    return im
eq=lambda x,y: artin(x)==artin(y)
print('Artin action satisfies the relations:',eq([1,2,1],[2,1,2]),eq([2,3,2],[3,2,3]),eq([1,3],[3,1]),' control s1s2=s2s1:',eq([1,2],[2,1]))
a,b=a_,b_
print('s1 a s1^-1 = a:',eq([1]+a+[-1],a)); print('s2 a s2^-1 = b:',eq([2]+a+[-2],b))
print('s1 b s1^-1 = b a^-1:',eq([1]+b+[-1],b+inv(a))); print('s2 b s2^-1 = b a^-1 b:',eq([2]+b+[-2],b+inv(a)+b))
print('(s1s2s3)^4 central:',all(eq([1,2,3]*4+[g],[g]+[1,2,3]*4) for g in(1,2,3)))
# (c) pi(u)
pi=lambda w:[(1 if g>0 else -1)*{1:1,2:2,3:1}[abs(g)] for g in w]
print('u has',len(u),'letters; pi(u) reduces freely to',free(pi(u)))
perm=[1,2,3,4]
for g in reversed(u): i=abs(g); perm[i-1],perm[i]=perm[i],perm[i-1]
print('permutation of u:',perm)
# (d) commutators
com=lambda x,y: x+y+inv(x)+inv(y)
u1=[1]+u+[-1]; c=com(u,u1); X=com(c,u); Y=com(c,u1)
print('letters after free reduction: c',len(free(c)),' [c,u]',len(free(X)),' [c,u\']',len(free(Y)))
# as words in the free group <a,b>, with s1 acting by S1
def fw(s):
    r=[]
    for ch,k in s: g=1 if ch=='a' else 2; r+=[g if k>0 else -g]*abs(k)
    return fr(r)
U0=fw(U); U1=ap(S1,U0)
C=fr(com(list(U0),list(U1))); XX=fr(com(list(C),list(U0))); YY=fr(com(list(C),list(U1)))
print('reduced lengths in the free group on a,b: u',len(U0),' u\'',len(U1),' c',len(C),' [c,u]',len(XX),' [c,u\']',len(YY))
# reduced Burau matrices over Z[t,1/t] in the basis c1,c2,c3 of the paper
def burau(word):
    I=[[{0:1} if i==j else {} for j in range(3)] for i in range(3)]
    def gen(i,e):
        M=[[dict(x) for x in r] for r in I]; i-=1
        # s_i c_i=-t c_i, s_i c_{i+1}=c_{i+1}+c_i, s_i c_{i-1}=c_{i-1}+t c_i
        if e>0:
            M[i][i]={1:-1}
            if i<2: M[i][i+1]={0:1}
            if i>0: M[i][i-1]={1:1}
        else:
            M[i][i]={-1:-1}
            if i<2: M[i][i+1]={-1:1}
            if i>0: M[i][i-1]={0:1}
        return M
    P=I
    for g in word:
        G=gen(abs(g),g); Q=[[{} for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                for k in range(3): 
                    if P[i][k] and G[k][j]: Q[i][j]=add(Q[i][j],mul(P[i][k],G[k][j]))
        P=Q
    return P
I=burau([])
print('Burau relations:',burau([1,2,1])==burau([2,1,2]),burau([2,3,2])==burau([3,2,3]),burau([1,3])==burau([3,1]),burau([1,-1])==I)
for nm,w in(('c',c),('[c,u]',X),("[c,u']",Y)):
    B=burau(free(w))
    print(nm,': Burau over Z is the identity:',B==I,'; modulo 2:',[[mod(x,2) for x in r] for r in B]==I,'; modulo 3:',[[mod(x,3) for x in r] for r in B]==[[mod(x,3) for x in r] for r in I])
print('u and u\' commute modulo 2:',[[mod(x,2) for x in r] for r in burau(free(c))]==I)
# Lawrence-Krammer matrices at random q,t modulo a large prime (a homomorphism: relations are checked)
P=2**61-1; import random; random.seed(17); q,t=random.randrange(2,P),random.randrange(2,P)
prs=list(itertools.combinations(range(1,5),2)); ix={p:k for k,p in enumerate(prs)}
def lk(k):
    M=[[0]*6 for _ in range(6)]
    for (i,j) in prs:
        col=ix[(i,j)]
        def put(p,v): M[ix[p]][col]=(M[ix[p]][col]+v)%P
        kk=(k,k+1)
        if (i,j)==kk: put(kk,t*q*q)
        elif j==k: put((i,k),1-q); put((i,k+1),q)
        elif j==k+1: put((i,k),1); put(kk,t*pow(q,k-i+1,P)*(q-1))
        elif i==k: put(kk,t*q*(q-1)); put((k+1,j),q)
        elif i==k+1: put((k,j),1); put((k+1,j),1-q)
        elif i<k and k+1<j: put((i,j),1); put(kk,t*pow(q,k-i,P)*(q-1)**2)
        else: put((i,j),1)
    return M
mm=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(6))%P for j in range(6)] for i in range(6)]
Id=[[int(i==j) for j in range(6)] for i in range(6)]
def minv(A):
    n=6; M=[r[:]+Id[i][:] for i,r in enumerate(A)]
    for k in range(n):
        p=next(i for i in range(k,n) if M[i][k]); M[k],M[p]=M[p],M[k]
        v=pow(M[k][k],-1,P); M[k]=[x*v%P for x in M[k]]
        for i in range(n):
            if i!=k and M[i][k]: f=M[i][k]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[k])]
    return [r[n:] for r in M]
G={k:lk(k) for k in(1,2,3)}; G.update({-k:minv(G[k]) for k in(1,2,3)})
def LK(w):
    A=Id
    for g in w: A=mm(A,G[g])
    return A
print('Lawrence-Krammer relations:',LK([1,2,1])==LK([2,1,2]),LK([2,3,2])==LK([3,2,3]),LK([1,3])==LK([3,1]),' control:',LK([1,2])==LK([2,1]))
print('identity under Lawrence-Krammer: c',LK(c)==Id,' [c,u]',LK(X)==Id,' [c,u\']',LK(Y)==Id,' control u u^-1',LK(u+inv(u))==Id)
