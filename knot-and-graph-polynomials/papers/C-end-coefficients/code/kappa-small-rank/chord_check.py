# Used for: Proposition prop:values, ranks 3 and 4 (third and fourth program).
# Build and run: sage -python FILE.
"""Second, independent implementation (no matroids, no group action, no covering formula).

circle(adj): decides whether a graph is a circle graph by searching directly for a chord diagram:
chords are inserted one at a time into a word in which every chord occurs twice; a chord interlaces
another exactly when one occurrence of the other lies between its two occurrences.
fsum(adj): f = sum over independent sets of (-1)^|C|, by the recursion f(G) = f(G-v) - f(G-N[v]).

Usage: python3 chord_check.py all r        every pair (X, Y) of sets of non-zero vectors of F_2^r
       python3 chord_check.py file r FILE  re-check lines "|f| f X Y circle" written by circle_test.py
"""
import sys, random
from functools import lru_cache

def fsum(adj):
    @lru_cache(maxsize=None)
    def F(live):
        if not live:
            return 1
        v = (live & -live).bit_length() - 1
        rest = live & ~(1 << v)
        return F(rest) - F(rest & ~adj[v])
    return F((1 << len(adj)) - 1)

def circle(adj):
    n = len(adj)
    if n == 0:
        return True
    # order: each vertex after the first of its component is adjacent to an earlier one
    order, seen = [], set()
    for s in range(n):
        if s in seen:
            continue
        seen.add(s); queue = [s]
        while queue:
            v = queue.pop(0); order.append(v)
            for w in range(n):
                if adj[v] >> w & 1 and w not in seen:
                    seen.add(w); queue.append(w)
    def rec(k, word, placed):
        if k == n:
            return True
        v = order[k]; target = adj[v] & placed
        P = [0]
        for u in word:
            P.append(P[-1] ^ (1 << u))
        L = len(word); tried = set()
        for i in range(L + 1):
            for j in range(i, L + 1):
                if P[i] ^ P[j] == target:
                    w2 = word[:i] + [v] + word[i:j] + [v] + word[j:]
                    key = tuple(w2)
                    if key in tried:
                        continue
                    tried.add(key)
                    if rec(k + 1, w2, placed | (1 << v)):
                        return True
        return False
    return rec(0, [], 0)

def graph(r, X, Y):
    V = list(range(1, 1 << r))
    xs = [V[i] for i in range(len(V)) if X >> i & 1]; ys = [V[j] for j in range(len(V)) if Y >> j & 1]
    k = len(xs); adj = [0] * (k + len(ys))
    for a, x in enumerate(xs):
        for b, y in enumerate(ys):
            if bin(x & y).count("1") & 1:
                adj[a] |= 1 << (k + b); adj[k + b] |= 1 << a
    return adj

if __name__ == "__main__":
    mode, r = sys.argv[1], int(sys.argv[2]); n = (1 << r) - 1
    if mode == "all":
        best = {}; best_any = 0
        for X in range(1 << n):
            for Y in range(1 << n):
                adj = graph(r, X, Y); f = abs(fsum(adj)); best_any = max(best_any, f)
                if f > best.get("circle", -1) and circle(adj):
                    best["circle"] = f
        print("r", r, "largest |f| over all pairs", best_any, "| over circle graphs", best["circle"])
    else:
        bad = agree = 0
        for line in open(sys.argv[3]):
            a, f, X, Y, c = map(int, line.split())
            adj = graph(r, X, Y)
            ok = (abs(fsum(adj)) == a) and (int(circle(adj)) == c)
            agree += ok; bad += (not ok)
            if not ok:
                print("DISAGREE", line.strip())
        print("lines", agree + bad, "agree", agree, "disagree", bad)
