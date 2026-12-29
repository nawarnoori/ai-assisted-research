"""String links with determinant 0 made from closed braids (M1_ctlnt.links): cut two neighbouring strands i,i+1 at the bottom, close the others.
(1) checks all identities of the proof on them, (2) checks the stacking formula, (3) prints the generators used in the proof."""
import sys,random
from collections import Counter
from M1_check import *
def opened(w,n,i):
    k=n-2-i
    return [('u',j) for j in range(i)]+[('u',2*i+2+j) for j in range(k)]+[('+' if l>0 else '-',i+abs(l)-1) for l in w]+[('n',2*i+2+j) for j in reversed(range(k))]+[('n',j) for j in reversed(range(i))]
rnd=random.Random(3); C=Counter(); M0=[]; gen={}
for l in open('M1_ctlnt.links'):
    w=[int(x) for x in l.split()[0].split(':')[1].split(',')]; n=max(map(abs,w))+1
    if l.split()[0].count(',')+1>int(sys.argv[1]): continue
    for i in range(n-1):
        for ww in (w,[-x for x in w]):        # the braid and its mirror image
            r=data(opened(ww,n,i))
            if r is None: C['not a string link with the strands in place']+=1; continue
            assert r['det0']; d=r['d']; Y=r['W']-r['v']; C['string links']+=1
            cut=next(x for x in strings(r['full'],r['L']) if x[0]==2)
            l1,l2=magnus(r['full'],cut,5,r['L']); m=l1.get('221',0); e1,e2=l2.get('21111',0),l1.get('12222',0)
            assert m==l2.get('112',0) and m%4==0 and (e1+e2-m//4)%2==0
            assert abs(d[3])==3*abs(m) and (Y+8*d[4])%32==0 and Y%16==0 and (Y-4*m)%32==0 and (r['W']-r['aa'])%8==0
            C['mu=%d eps=(%d,%d) (W-v)/16 mod 2 = %d'%(m,e1%2,e2%2,Y//16%2)]+=1
            M0.append((r,m,l1,l2)); key=(m,e1%2,e2%2); cost=(len(ww),len(r['ev']))
            if abs(m)==4 and (key not in gen or cost<gen[key][0]): gen[key]=(cost,ww,n,i,r,e1,e2)
for k in sorted(C): print(k,C[k])
for k in range(int(sys.argv[2])):
    (x,mx,x1,x2),(y,my,y1,y2)=rnd.choice(M0),rnd.choice(M0); z=data(x['ev']+y['ev'])
    assert z['det0'] and z['W']==x['aa']*y['W']+y['aa']*x['W']-x['aa']*y['aa'] and z['v']==x['v']*y['v']
    cut=next(c for c in strings(z['full'],z['L']) if c[0]==2); l1,l2=magnus(z['full'],cut,5,z['L'])
    for a,b,c in ((l1,x1,y1),(l2,x2,y2)):
        bad=[(k,a.get(k,0),b.get(k,0),c.get(k,0)) for k in sorted(set(a)|set(b)|set(c),key=lambda k:(len(k),k)) if k and a.get(k,0)!=b.get(k,0)+c.get(k,0)]
        if bad: print(mx,my,cut[:2],bad[:12]); sys.exit()
        assert all(a.get(k,0)==b.get(k,0)+c.get(k,0) for k in set(a)|set(b)|set(c) if k)
    assert (z['W']-z['v']-4*(mx+my))%32==0
print('stacking: formula for W, additivity of the Magnus coefficients up to degree 5, rule:',sys.argv[2],'pairs ok')
print('GENERATORS (braid word, strands, index of the first cut strand):')
for k,(c,w,n,i,r,e1,e2) in sorted(gen.items()):
    a=lambda V:(-ucoef(V,2)[2]//3)%2
    print('mu',k[0],'mu(211112)',e1,'mu(122221)',e2,'| word',w,'n',n,'cut',i,'| V1(-1),V2(-1)',at1(r['V1']),at1(r['V2']),'Arf',a(r['V1']),a(r['V2']),'| W',r['W'],'| V_L(-1)=0:',r['det0'],'| (W-v) mod 32:',(r['W']-r['v'])%32)

if len(sys.argv)>3:                           # stacks of 2 to 6 non-trivial pieces for the large test
    N=[x for x in M0 if x[1] or x[0]['W']!=x[0]['v']]; f=open('M1_t_stack.links','w')
    for k in range(int(sys.argv[3])):
        c=[rnd.choice(N) for _ in range(rnd.randint(2,6))]; ev=[('u',0),('u',1)]+sum((x[0]['ev'] for x in c),[])+[('n',1),('n',0)]
        print('st%d:%d'%(k,sum(x[1] for x in c)),*['%s %d'%e for e in ev],file=f)
