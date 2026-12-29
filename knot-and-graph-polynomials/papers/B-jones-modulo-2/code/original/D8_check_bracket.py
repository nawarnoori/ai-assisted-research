"""Independent check: Jones polynomial with integer coefficients from the PD code alone.

Crossing by crossing state sum: a state is a matching of the open arc ends, with a Laurent
polynomial in A as coefficient. Shares no code with D8_unipotents.py.
Usage: python3 -I D8_check_bracket.py FILE

Used in: the tests of Section 4 (first research version of the state sum).
"""
import sys, json
def bracket(pd):
    left = list(range(len(pd))); states = {(): {0: 1}}; open_ = set()
    seen_arcs = set()
    while left:
        c = max(left, key=lambda c: sum(a in open_ for a in pd[c])); left.remove(c)
        a, b, cc, d = pd[c]; new = {}
        for m, poly in states.items():
            for pairs, e in ((((a, b), (cc, d)), 1), (((a, d), (b, cc)), -1)):
                adj = {}
                for x, y in m: adj[x] = y; adj[y] = x
                loops = 0
                for x, y in pairs:
                    if x == y: loops += 1; continue
                    # joining arc labels x and y: an arc already open continues to its partner
                    px, py = adj.pop(x, None), adj.pop(y, None)
                    if px == y: loops += 1; continue
                    ex = x if px is None else px; ey = y if py is None else py
                    adj[ex] = ey; adj[ey] = ex
                key = tuple(sorted((x, y) for x, y in adj.items() if x < y))
                q = {k + e: v for k, v in poly.items()}
                for _ in range(loops):
                    r = {}
                    for k, v in q.items(): r[k+2] = r.get(k+2, 0) - v; r[k-2] = r.get(k-2, 0) - v
                    q = r
                t = new.setdefault(key, {})
                for k, v in q.items(): t[k] = t.get(k, 0) + v
        states = new
        for x in pd[c]: open_ ^= {x}
    assert list(states) == [()]
    p = {k: v for k, v in states[()].items() if v}; q = {}
    while p:                                                  # divide once by -A^2 - A^-2
        k = max(p); v = -p[k]; q[k-2] = v
        for j in (k, k-4):
            p[j] = p.get(j, 0) + v
            if not p[j]: del p[j]
    return q
def writhe(pd):
    n = 2 * len(pd); w = 0
    for a, b, c, d in pd: w += -1 if (d - b) % n == 1 else 1     # X[i,j,k,l]: l = j+1 is a negative crossing in this list order
    return w
def jones(pd):
    w = writhe(pd); q = bracket(pd); out = {}
    for k, v in q.items():
        e = k - 3 * w; assert e % 4 == 0; out[-e // 4] = v * (-1) ** w
    return {k: v for k, v in out.items() if v}
if __name__ == "__main__":
    f = [3, 3, 3, 3, 7, 7]
    trefoil = jones([[1, 4, 2, 5], [3, 6, 4, 1], [5, 2, 6, 3]]); assert trefoil in ({1: 1, 3: 1, 4: -1}, {-1: 1, -3: 1, -4: -1}), trefoil
    good = bad = 0; classes = {}
    for line in open(sys.argv[1]):
        r = json.loads(line); v = jones(r["pd"])
        assert sum(v.values()) == 1 and sum(k * c for k, c in v.items()) == 0        # V(1) = 1, V'(1) = 0
        odd = sorted(k for k in v if v[k] % 2)
        got = "".join("1" if k in odd else "0" for k in range(odd[0], odd[-1] + 1))
        want = r["predicted"][::2]
        ok = got == want and set(r["predicted"][1::2]) <= {"0"}
        good += ok; bad += not ok
        print("n", r["n"], "k", r["k"], "crossings", r["crossings"], "lowest power", odd[0], "V mod 2", got, "agrees" if ok else "DISAGREES " + want, flush=True)
    print("agree", good, "disagree", bad)
