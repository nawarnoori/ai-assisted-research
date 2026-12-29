"""Checks Theorems A, B, C on the output of T2_eval."""
import sys
from collections import Counter
for f in sys.argv[1:]:
    c = Counter(); ex = {}
    for line in open(f):
        head, _, tail = line.partition('|')
        p = head.split()
        if p[1] == 'ERROR': c['ERROR'] += 1; continue
        mu, lk0 = int(p[1]), p[3] == '1'
        w = dict(x.split(':') for x in p[4:]); full = (1 << mu) - 1
        c['links'] += 1; c[f'mu={mu}'] += 1
        if not lk0: c['lk!=0'] += 1; continue
        if 'pole' in w.values(): c['pole'] += 1; continue
        w = {int(a): int(b) for a, b in w.items()}
        assert all(abs(v) < 2**60 for v in w.values())
        pr = lambda S: __import__('math').prod(w[1 << i] for i in range(mu) if S >> i & 1)
        W = w[full]; d = W - pr(full)
        if d: c['W!=prod'] += 1; c['diff=32*odd'] += (d % 64 == 32); c['|diff|=32'] += abs(d) == 32
        def bad(k):
            c[k] += 1; ex.setdefault(k, line.strip()[:150])
        if d % 16: bad('FAIL16')
        if d % 32: bad('FAIL32')
        if W % 8 != 1: c['W!=1 mod 8'] += 1; ex.setdefault('W!=1 mod 8', line.strip()[:150])
        if W < 0 or round(W**.5)**2 != W: c['W not a square'] += 1; ex.setdefault('nsq', line.strip()[:150])
        if mu >= 3:
            pairs = [(1 << i) | (1 << j) for i in range(mu) for j in range(i)]
            s = sum(w[S] - pr(S) for S in pairs)
            c['C tested'] += 1
            if d - s: c['C nontrivial (d!=sum of pairs)'] += 1
            if (d - s) % 64: bad('FAIL-C')
        if tail:
            for t in tail.split():
                if t.startswith(('L2', 'P5', 'FAIL', 'D', 'skip', 'bad', 'rat', 'colour', 'sq', 'notsq')): c[t] += 1
            if 'FAIL' in tail: ex.setdefault('delta', line.strip())
    print(f, dict(c)); 
    for k, v in ex.items(): print('   ', k, v)
