"""Theorem B(1) (the case of one component) on the stored Jones polynomials of the project, knots with up to 16 and 17 crossings (polynomials computed by others)."""
import sys, collections
t = collections.Counter(); top = collections.Counter(); bad = 0
for fn in sys.argv[1:]:
    for line in open(fn):
        name, rest = line.rstrip("\n").split(",", 1); p = rest.split("|"); co = [int(x) for x in p[1].split()]
        n = int("".join(ch for ch in name[:2] if ch.isdigit()))
        while co and co[0] == 0: co.pop(0)
        while co and co[-1] == 0: co.pop()
        if n - (len(co) - 1) != 2: continue
        e = max(abs(co[0]), abs(co[-1])); t[n] += 1; top[n] = max(top[n], e); bad += e > (n - 2) // 3 or min(abs(co[0]), abs(co[-1])) != 1
print("c: knots with d = 2, largest end, bound"); [print("  ", n, t[n], top[n], (n - 2) // 3) for n in sorted(t)]; print("exceptions", bad)
