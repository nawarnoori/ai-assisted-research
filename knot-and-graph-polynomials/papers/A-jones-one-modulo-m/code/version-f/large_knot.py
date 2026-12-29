"""Direct checks of the knot G_1 for m = 5 of Theorem C, a diagram with 397 crossings (the proof does not need them).

Run in the SageMath image, from the folder of the paper, with Regina's Python package in pylib:
    sage -python code/version-f/large_knot.py [REGINA_FOLDER] > outputs/version-f/large_knot.txt
1. Regina simplifies the diagram after the change of c2 and after the change of c3; no crossing left means the unknot.
2. The Alexander polynomial: a minor of the Alexander matrix has degree at most 396 in t, and each row has entries 1 - t,
   t, -1, whose absolute coefficients add up to 4, so every coefficient of the minor is at most 4^396 in absolute value.
   The minor is computed modulo primes whose product exceeds 2 * 4^396, at 397 points for each prime.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(Path(__file__).resolve().parent), sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "pylib")]
import regina  # noqa: E402
from sage.all import GF, matrix, previous_prime, PolynomialRing  # noqa: E402
from diagrams import change, from_pd, to_pd  # noqa: E402

entry = json.loads((ROOT / "outputs/version-f/glued.json").read_text())["G_1 for 5"]
D = from_pd(entry["pd"])
for name in ("c2", "c3"):
    link = regina.Link.fromPD([[e + 1 for e in x] for x in to_pd(change(D, [entry[name]]))])
    for attempt in range(1, 31):
        link.simplify()
        if link.size() == 0:
            break
    print(f"changing {name}: {link.size()} crossings left after {attempt} calls of simplify", flush=True)

# Arcs of the diagram: the over strand keeps its arc through a crossing.
parent = {}


def find(x):
    while parent.get(x, x) != x:
        x = parent[x]
    return x


for eps, bl, br, tl, tr in D:
    x, y = (bl, tr) if eps > 0 else (br, tl)
    if find(x) != find(y):
        parent[find(x)] = find(y)
number, rows = {}, []
for eps, bl, br, tl, tr in D:                            # row: (1 - t) over + t (or -1) incoming + (-1 or t) outgoing
    over, into, out = [number.setdefault(find(x), len(number)) for x in ((bl, br, tl) if eps > 0 else (br, bl, tr))]
    rows.append(((over, (1, -1)), (into, (0, 1) if eps > 0 else (-1, 0)), (out, (-1, 0) if eps > 0 else (0, 1))))
n = len(D) - 1
bound, product, prime, shapes = 2 * 4 ** n, 1, 2 ** 23, set()
primes = 0
while product <= bound:
    prime = previous_prime(prime)
    field = GF(prime)
    constant, linear = matrix(field, n, n), matrix(field, n, n)
    for i, row in enumerate(rows[:n]):
        for j, (c0, c1) in row:
            if j < n:
                constant[i, j] += c0
                linear[i, j] += c1
    ring = PolynomialRing(field, "t")
    points = [(field(x), (constant + field(x) * linear).determinant()) for x in range(n + 1)]
    minor = ring.lagrange_polynomial(points)
    shapes.add(tuple((e, int(c) if c < prime // 2 else int(c) - prime) for e, c in enumerate(minor.list()) if c))
    product *= prime
    primes += 1
assert len(shapes) == 1, "the primes do not agree on a polynomial with small coefficients"
print(f"Alexander polynomial from {primes} primes: the minor is {[f'{c}*t^{e}' for e, c in shapes.pop()]}")
