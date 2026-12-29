# Paper A uses this for test (a) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""For every knot in a sorted hit list, divide (V - 1)/5 by f and then by s = 1 - t + t^2
as often as possible, and print what is left.

    python3 knot-tables/twist/all-lengths/quotients_of_new_knots.py check-outputs/FILE.txt

f = (1 - t)(1 - t^3)(1 + t^2)(1 - t + t^2). The input is an output of classify_all.sh.
"""
import re, sys, ast
F = [1, -2, 3, -4, 4, -4, 3, -2, 1]
S = [1, -1, 1]
def divide(a, b):
    """Exact division of coefficient lists (lowest power first); None if not exact."""
    a = a[:]; q = []
    while len(a) >= len(b):
        c = a[0]; q.append(c)
        for i, x in enumerate(b):
            a[i] -= c * x
        a.pop(0)
    return q if not any(a) else None
text = open(sys.argv[1]).read()
for head, jones, low in re.findall(r"^((?:NOT A TABLE|table knot)[^\n]*)\n(?:[^\n]*\n)?\s+Jones (\[[^\]]*\]) lowest power (-?\d+)", text, re.M):
    v = ast.literal_eval(jones); low = int(low)
    v[-low] -= 1
    while v and v[0] == 0: v.pop(0); low += 1
    while v and v[-1] == 0: v.pop()
    assert all(c % 5 == 0 for c in v), head
    u = divide([c // 5 for c in v], F)
    powers = 0
    while u is not None and divide(u, S) is not None:
        u = divide(u, S); powers += 1
    print(head[:70]); print("    (V - 1)/(5 f) = t^%d s^%d * %s" % (low, powers, u))
