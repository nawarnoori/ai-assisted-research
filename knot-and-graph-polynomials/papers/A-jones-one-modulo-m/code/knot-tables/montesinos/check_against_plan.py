# Paper A uses this for test (d), Montesinos knots. How to run it: see README.md of the paper folder.
"""Compare montesinos-scan (Rust) with the slow reference in montesinos_plan.py.

    python3 knot-tables/montesinos/check_against_plan.py MAX_CROSSINGS < RUST_OUTPUT

RUST_OUTPUT is the output of `montesinos-scan W 3 MAX_CROSSINGS 2 2 3`. This script goes
through the same rings of three rational tangles with plain dictionary arithmetic and no
quick test, and prints whether the two sets of hit lines are the same.
"""
import sys
from montesinos_plan import rational, tangle_sum, closure, jones
limit = int(sys.argv[1])
def compositions(n):
    if n == 0:
        yield []
    for first in range(1, n + 1):
        for rest in compositions(n - first):
            yield [first] + rest
tangles, seen = [], set()
for crossings in range(2, limit - 3):
    for comp in compositions(crossings):
        if len(comp) % 2:
            continue
        for sign in (1, -1):
            twists = [sign * c for c in comp]
            t = rational(twists)
            key = (tuple(sorted(t[0].items())), tuple(sorted(t[1].items())))
            if key in seen:
                continue
            seen.add(key)
            tangles.append((twists, crossings, t))
lines = set()
for shift in range(-2, 3):
    start = rational([shift])
    for i, (tw1, c1, t1) in enumerate(tangles):
        s1 = tangle_sum(start, t1)
        for j in range(i, len(tangles)):
            tw2, c2, t2 = tangles[j]
            if abs(shift) + c1 + c2 + 2 > limit:
                break
            s2 = tangle_sum(s1, t2)
            for k in range(i, len(tangles)):
                tw3, c3, t3 = tangles[k]
                total = abs(shift) + c1 + c2 + c3
                if total > limit:
                    break
                v = jones(closure(tangle_sum(s2, t3)))
                if v is None or 0 not in v:
                    continue
                minus = dict(v); minus[0] -= 1
                if not any(minus.values()):
                    continue
                low = min(v)
                coefficients = " ".join(str(v.get(e, 0)) for e in range(low, max(v) + 1))
                names = "/".join(".".join(map(str, tw)) for tw in (tw1, tw2, tw3))
                for m in (2, 3):
                    if all(c % m == 0 for c in minus.values()):
                        lines.add("%d,%d,%d,%s,%d,%s" % (m, total, shift, names, low, coefficients))
# Lines starting with `term` (single powers of t) are a later addition that this
# reference does not compute, so they are left out of the comparison.
rust = set(line.strip() for line in sys.stdin if line.strip() and not line.startswith("term"))
print("reference lines:", len(lines), "; Rust lines:", len(rust), "; the same:", lines == rust)
for line in sorted(lines ^ rust)[:5]:
    print("  differs:", line)
