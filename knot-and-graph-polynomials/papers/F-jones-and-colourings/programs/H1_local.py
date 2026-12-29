# (1) the potentials of Lemma 4, for every crossing on 5,7,9 strands, over the integers; (2) Q_c = Theta on five strands.
from H1_check import *
random.seed(5)
def reg(v): 
    a=[0]
    for x in v: a.append(x-a[-1])
    assert a[-1]==0; return a
def rw(n):
    a=[0]+[random.randint(-9,9) for _ in range(n-1)]+[0]; return np.array([a[i]+a[i+1] for i in range(n)],dtype=object)
ar=lambda a,b,i,j:a[i]*b[j]-a[j]*b[i]
def g(v,w,n): a,b=reg(v),reg(w); return [ar(a,b,k-1,k) for k in range(1,n+1)]
def Z(v,vv,y,yy,n): G,H=g(v,vv,n),g(y,yy,n); return sum(G[j]*H[k]-G[k]*H[j] for j in range(n) for k in range(j+1,n))
def Z1(v,vv,y,n): G=g(v,vv,n); return sum(G[k]*y[k] for k in range(n))
def Z2(v,y,yy,n): a=reg(v); H=g(y,yy,n); return sum((-1)**(k+1)*(a[k]-a[k+1])*H[k] for k in range(n))
def Z3(v,y,n): return sum((-1)**(k+1)*v[k]*y[k] for k in range(n))
bad=0;tot=0
for n in (5,7,9):
    Om=form(n); alt=np.array([(-1)**i for i in range(n)],dtype=object); f0=np.array([1]*n,dtype=object)
    for i in range(1,n):
        G=b0(-i,n)
        for _ in range(20):
            v,vv,y,yy=[rw(n) for _ in range(4)]; cv=lambda v:v.dot(Om)
            p=lambda k,kk,y,yy:(k[i-1]*kk[i]-k[i]*kk[i-1])*(y[i-1]*yy[i]-y[i]*yy[i-1])
            q=lambda a,b,c,d:p(cv(a),cv(b),c,d)
            I=[G.dot(u) for u in (v,vv,y,yy)]
            t=[q(v,vv,y,yy)-q(y,yy,v,vv)==-2*(Z(*I,n)-Z(v,vv,y,yy,n)),
               q(v,vv,y,yy)+q(y,yy,v,vv)+q(vv,y,v,yy)+q(v,yy,vv,y)+q(y,v,vv,yy)+q(vv,yy,y,v)==0,
               p(cv(v),cv(vv),y,f0)==-(Z1(I[0],I[1],I[2],n)-Z1(v,vv,y,n)),
               p(alt,cv(v),y,yy)==-(Z2(I[0],I[2],I[3],n)-Z2(v,y,yy,n)),
               2*p(alt,cv(v),f0,y)==-(Z3(I[0],I[2],n)-Z3(v,y,n))]
            tot+=1; bad+=not all(t)
            if not all(t) and bad<4: print(n,i,t)
print('crossing identities: cases',tot,'failures',bad)
n=5; Om=form(5); f=0
br=lambda a,b:a.dot(Om).dot(b)
for _ in range(200):
    v,vv,y,yy=[rw(5) for _ in range(4)]
    _,q=Qtensor([1,2,3,4]*10,5,10**12,[v.dot(Om),vv.dot(Om)],[y,yy])
    f+=(q[0,0]-(4*(br(v,y)*br(vv,yy)-br(v,yy)*br(vv,y))+8*br(v,vv)*br(y,yy)))%10**12!=0
print('Q_c = 4(<v,y><v\',y\'>-<v,y\'><v\',y>)+8<v,v\'><y,y\'>: failures',f,'of 200')
