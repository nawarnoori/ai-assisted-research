"""The condition of Aiello, Baader and Ferretti modulo 3 (Table 3 and Section 6 of the paper).

allowed(low, values) tests whether the polynomial with lowest power `low` and coefficients `values`
satisfies the condition, and returns the names of the matching families, or None.
order(values) is the order of t = -1 as a root of the polynomial modulo 3.
This file is a library and is not run on its own.
"""
F = [1, -2, 3, -4, 4, -4, 3, -2, 1]
def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def remainder(low, values):
    shift = low % 36
    poly = [0] * shift + [v % 3 for v in values]
    while len(poly) > 8:
        top = poly.pop()
        if top:
            for k in range(8):
                poly[len(poly) - 8 + k] = (poly[len(poly) - 8 + k] - top * F[k]) % 3
    return tuple(poly + [0] * (8 - len(poly)))
h = mul(mul([-1, 0, 0, 1], [-1, 1]), [1, 0, 1]); h2 = mul(h, [-1, 2])
pad = lambda v: list(v) + [0] * (8 - len(v))
families = {"(i)": ([1], h), "(ii)": ([0, 1, 0, 1, -1], h2), "(iii)": ([0, 0, 1, 0, 1, -1, 1, -1], h), "(iv)": ([0, 2, -2, 3, -3, 2, -2, 1], h2)}
reference = {}
for label, (base, step) in families.items():
    for n in range(3):
        key = tuple((x + n * y) % 3 for x, y in zip(pad(base), pad(step)))
        reference.setdefault(key, []).append(f"{label} n={n}")
def allowed(low, values):
    return reference.get(remainder(low, values))


def order(v):
    k = 0
    v = [c % 3 for c in v]
    while any(v):
        q, carry = [], 0
        for c in reversed(v):
            carry = (c - carry) % 3
            q.append(carry)
        if q[-1]:
            return k
        v = list(reversed(q[:-1])); k += 1
    return k
