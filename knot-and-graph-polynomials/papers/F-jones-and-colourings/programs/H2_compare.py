import sys,subprocess
L=[l.split() for l in open(sys.argv[1])]; inp=''.join('braid %s %s\n'%(l[0],' '.join(reversed(l[8:]))) for l in L)
out=subprocess.run([sys.argv[2]],input=inp,capture_output=True,text=True).stdout.strip().split('\n')
good=0
for l,o in zip(L,out):
    v=[int(x) for x in l[1:7]]; q=[int(x) for x in o.split()[:6]]; ok=False
    for k in range(2187):
        if v==q or [-x%729 for x in v]==q: ok=True; break
        v=[((v[j-1] if j else 0)-v[j])%729 for j in range(6)]
    good+=ok
print('own V agrees with M18_eval up to units +-t^i modulo (729, x^6):',good,'of',len(L))
