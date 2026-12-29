"""(1) one-circle diagrams: number of components = 1 + nullity(adjacency matrix + identity) mod 2; the hexagon gives 3.
(2) the graphs with c = 2P and c = 2P+1 (E reduced): the number of components is P and P-1. (3) table rows needed for c = 7."""
import random
from R19_lib import *
from R19_zigzag import chords, diagram, alt, rank2
from R19_doubled_random import random_class
def n1(ch):
    rows = [sum(1 << j for j in range(len(ch)) if j != i and alt(ch[i], ch[j])) | 1 << i for i in range(len(ch))]; return len(ch) - rank2(rows)
bad = 0
for _ in range(3000):
    a, b = random.randint(1, 7), random.randint(1, 7); pts = list(range(2 * (a + b))); random.shuffle(pts)
    ch = [c + (0,) for c in random_class(sorted(pts[:2 * a]))] + [c + (1,) for c in random_class(sorted(pts[2 * a:]))]
    bad += components(diagram(ch, 2 * (a + b))) != 1 + n1(ch)
ch, N = chords(3, 1); D = diagram(ch, N)
print("components = 1 + nullity(Adj+I): 3000 random pictures, failures", bad, "; hexagon:", components(D), "components,", len(D), "crossings, ends", ends(D)[:3])
for P in range(2, 11):
    N = Net(); E = N.edge; x = [N.ser(E(0), E(0)) for _ in range(P)]; D0, _ = N.close(N.par(E(1), *x))
    N = Net(); E = N.edge; x = [N.ser(E(0), E(0)) for _ in range(P - 1)]; Db, _ = N.close(N.par(E(1), *x, N.ser(E(0), N.par(E(0), E(0)))))
    N = Net(); E = N.edge; e = [E(1)] + [E(0) for _ in range(2 * P + 1)]; s = [0]; t = []; rot = []
    for i in range(P): rot.append([2 * (2 * i + 1) + 1, 2 * (2 * i + 2)])
    # edges 2i+1 : u1 - v_i, 2i+2 : v_i - u2 ; the last edge 2P+1 joins v_(P-2) and v_(P-1), which are neighbours in the ring
    k = 2 * P + 1; rot[P - 2] = [rot[P - 2][0], 2 * k, rot[P - 2][1]]; rot[P - 1] = [rot[P - 1][0], rot[P - 1][1], 2 * k + 1]
    s = [0] + [2 * (2 * i + 1) for i in range(P)]; t = [1] + [2 * (2 * i + 2) + 1 for i in range(P)][::-1]
    best = rot + [s, t]            # the nullity does not depend on the cyclic orders
    print(f"P={P}: c=2P: components {components(D0)}; c=2P+1, one doubled edge: components {components(Db)}; c=2P+1, two joined common neighbours: components (nullity) {laplacian_nullity(best)}")
