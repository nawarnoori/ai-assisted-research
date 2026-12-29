"""Result 10 for arbitrary Gamma: random bipartite chord pictures, every chord doubled (or replaced by an even number of copies; also the case of some undoubled chords as a contrast)."""
import random, sys, collections
from R19_lib import *
from R19_zigzag import alt, diagram, f, rank2
def random_class(points):          # random disjoint chords on the given points
    p = list(points); out = []
    def go(l):
        if not l: return
        j = random.randrange(1, len(l), 2); out.append((l[0], l[j])); go(l[1:j]); go(l[j + 1:])
    go(p); return out
if __name__ == '__main__':
    random.seed(7); done = bad = 0; vals = collections.Counter(); contrast = 0; ccount = 0
    while done < 3000:
        a, b = random.randint(1, 7), random.randint(1, 7); N = 2 * (a + b); pts = list(range(N)); random.shuffle(pts)
        X = [c + (0,) for c in random_class(sorted(pts[:2 * a]))]; Y = [c + (1,) for c in random_class(sorted(pts[2 * a:]))]; ch = X + Y
        adj = {i: frozenset(j for j in range(len(ch)) if alt(ch[i], ch[j])) for i in range(len(ch))}
        v = f(adj, adj)
        if v == 0 and random.random() < .97: continue
        ch2 = [(2 * i + e, 2 * j + 1 - e, k) for i, j, k in ch for e in (0, 1)]
        D = diagram(ch2, 2 * N); r = rank2(sum(1 << j for j in adj[i]) for i in adj) // 2; c = len(D); B = bracket(D)
        a1, b1 = B.get(c + 2 * sA(D) - 2, 0), B.get(-c - 2 * sB(D) + 2, 0); span = (max(B) - min(B)) // 4
        ok = components(D) == 1 and sA(D) == 1 and genus2(D) == 2 * r and a1 == v and b1 == 1 and (v == 0 or span == c - r) and (v != 0 or span < c - r)
        bad += not ok; done += 1; vals[abs(v)] += 1
        D1 = diagram(ch, N); B1 = bracket(D1); ccount += 1; contrast += abs(B1.get(-len(D1) - 2 * sB(D1) + 2, 0)) != 1
    print(f"{done} random pictures with 2 to 14 chords; |f| values {dict(sorted(vals.items()))}; failures {bad}; for the undoubled diagram D the other potential end is not +-1 in {contrast} of {ccount} cases")

    from R19_zigzag import chords
    vals = collections.Counter(); bad = 0
    for _ in range(2000):                # the pictures of Gamma_3 .. Gamma_7 with up to 4 chords removed, and disjoint unions of two of them
        parts = []; off = 0
        for _ in range(random.choice((1, 1, 2))):
            ch, N = chords(random.randint(3, 7), 1); drop = set(random.sample(range(len(ch)), random.randint(0, 4)))
            parts += [(i + off, j + off, k) for q, (i, j, k) in enumerate(ch) if q not in drop]; off += N
        pos = {p: q for q, p in enumerate(sorted(x for c in parts for x in c[:2]))}; ch = [(pos[i], pos[j], k) for i, j, k in parts]
        adj = {i: frozenset(j for j in range(len(ch)) if alt(ch[i], ch[j])) for i in range(len(ch))}; v = f(adj, adj)
        D = diagram([(2 * i + e, 2 * j + 1 - e, k) for i, j, k in ch for e in (0, 1)], 4 * len(ch)); r = rank2(sum(1 << j for j in adj[i]) for i in adj) // 2; c = len(D); B = bracket(D)
        a1, b1 = B.get(c + 2 * sA(D) - 2, 0), B.get(-c - 2 * sB(D) + 2, 0); span = (max(B) - min(B)) // 4
        bad += not (components(D) == 1 and sA(D) == 1 and genus2(D) == 2 * r and a1 == v and b1 == 1 and (span == c - r if v else span < c - r)); vals[abs(v)] += 1
    print(f"2000 pictures made from Gamma_3 .. Gamma_7: |f| values {dict(sorted(vals.items()))}; failures {bad}")
