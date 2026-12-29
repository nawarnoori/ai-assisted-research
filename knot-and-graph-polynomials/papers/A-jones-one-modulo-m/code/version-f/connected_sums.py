"""Searches all pairs of two different knots whose connected sum is trivial modulo a prime power (Section 15.2).

Run from the folder of the paper (plain Python, a few minutes):
    python3 code/version-f/connected_sums.py > outputs/version-f/connected_sums.txt
Input: the census knots for which V is a single power t^k modulo some m > 1 (outputs/knot-tables/moduli), and the knots of Tables 3 and 9 and Q_4' in
outputs/version-f/codes.json. For each prime power q it prints the pairs with the fewest crossings for which
V_1 V_2 = 1 modulo q. A star means the mirror image. The pairs that the paper names are computed again by checks.py.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from diagrams import flip, from_pd, g, jones, minus1, mul  # noqa: E402

knots = []                                               # name, crossings, largest m, k, V, where V = t^k modulo m
for name in ("rust_upto16", "rust_17n-hyp", "rust_18n-hyp", "rust_19n-hyp"):
    for line in (ROOT / f"outputs/knot-tables/moduli/{name}.csv").read_text().splitlines():
        knot, _, _, modulus, power, polynomial = line.split(",")
        low, values = polynomial.split("|")
        V = {int(low) + i: int(c) for i, c in enumerate(values.split()) if int(c)}
        assert int(modulus) == g({k - int(power): c for k, c in V.items()}) > 1
        knots.append((knot, int(knot[:2]), int(modulus), int(power), V))
for name, code in json.loads((ROOT / "outputs/version-f/codes.json").read_text()).items():
    if name.startswith(("outside", "six", "Q_4")):
        V = jones(from_pd(code))
        knots.append((name, len(code), g(V), 0, V))
print(len(knots), "knots, by m:", {m: sum(k[2] == m for k in knots) for m in range(2, 7)})


def reduced(F, q):
    return {k: c % q for k, c in F.items() if c % q}


def inverse(V, power, q):
    """1/V modulo q for V = t^power (1 + N) with N nilpotent modulo q."""
    minus_n = {k: -c for k, c in minus1({k - power: c for k, c in V.items()}).items()}
    term, total = {0: 1}, {0: 1}
    while term := reduced(mul(term, minus_n), q):
        for k, c in term.items():
            total[k] = total.get(k, 0) + c
    return reduced({k - power: c for k, c in total.items()}, q)


for p, powers in ((2, (4, 8, 16, 32)), (3, (9, 27)), (5, (25, 125))):
    listed = sorted(((n, name + star, W, k) for name, n, m, power, V in knots if m % p == 0
                     for star, W, k in (("", V, power), ("*", flip(V), -power))), key=lambda x: x[:2])
    for q in powers:
        first, found = {}, []
        for i, (_, _, W, _) in enumerate(listed):
            first.setdefault(tuple(sorted(reduced(W, q).items())), i)
        for i, (n, name, W, k) in enumerate(listed):
            j = first.get(tuple(sorted(inverse(W, k, q).items())))
            if j is not None and j >= i:
                found.append((n + listed[j][0], name, listed[j][1], g(mul(W, listed[j][2]))))
        print(f"modulus {q}: {len(found)} knots have a partner; the smallest sums (crossings, knot, knot, g):", sorted(found)[:5])
