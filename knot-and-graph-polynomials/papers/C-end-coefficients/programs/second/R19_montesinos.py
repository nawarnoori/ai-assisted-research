"""Links that attain the bound of Result 9: rings of -1/k, 1/2 (h times), 2/3 (a times), 3/5 (b times). Own bracket from plane diagrams."""
import collections
from R19_lib import *
def ring(k, h, a, b):
    N = Net(); E = N.edge
    xs = [N.ser(*[E(1) for _ in range(k)])]
    xs += [N.ser(E(0), E(0)) for _ in range(h)]
    xs += [N.ser(E(0), N.par(E(0), E(0))) for _ in range(a)]
    xs += [N.ser(E(0), N.par(E(0), N.ser(E(0), E(0)))) for _ in range(b)]
    return N.close(N.par(*xs))
tab = {}; bad = 0; cnt = 0
for k in range(2, 6):
    for h in range(0, 9):
        for a in range(0, 6):
            for b in range(0, 3):
                n = h + a + b
                if n < 2: continue
                cr, rot = ring(k, h, a, b); c = len(cr)
                if c > 22: continue
                span, hi, lo, B = ends(cr); mu = components(cr); e = max(abs(hi), abs(lo)); cnt += 1
                assert mu == laplacian_nullity(rot) and connected(cr)
                if c - span != 2 or e != n: bad += 1; print("unexpected", k, h, a, b, c, span, e)
                bd = min((c + mu - 3) // 3, (c - 2) // 2); bad += e > bd
                if e == bd: tab.setdefault((mu, c), (k, h, a, b, e))
print(cnt, "reduced Montesinos diagrams with n = h+a+b >= 2 and c <= 22; all have c-span = 2 and larger end n and satisfy the bound; failures:", bad)
for mu in range(1, 9):
    print("mu", mu, "bound attained at c =", [c for c in range(4, 23) if (mu, c) in tab], " not attained by this family at c =", [c for c in range(max(4, 2 * mu), 23) if (mu, c) not in tab])
