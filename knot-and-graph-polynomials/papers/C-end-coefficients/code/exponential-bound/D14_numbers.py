# Used for: Theorem thm:better and Appendix sec:cases.
# Build and run: see README.md of the folder code.
"""D14 (referee of D12, sections 9 to 15): the inequalities of Theorem A' in exact fractions, the constant of
Theorem B', the best rate of the list, the limit of section 13, the stored lists of circle graphs, and a sum of
weights below 1 for a picture made by Dbl. Uses no code of D12.   Run: python3 D14_numbers.py
"""
from fractions import Fraction as F

t, b, g = F(1000, 1677), F(2000, 1677), F(263, 250)
a = 1 / (t * b**2 * g**2)
INEQ = {'S1': [(1, 3, 2)] * 2, 'S2': [(1, 3, 1), (2, 4, 3)], 'I1': [(2, 4, 3), (1, 2, 2)], 'I2': [(2, 3, 3)] * 2,
        'I3': [(2, 3, 5), (1, 2, 2)], 'I4.0': [(2, 3, 4)] * 2, 'I4.b': [(2, 3, 4), (4, 6, 5), (3, 4, 4)],
        'I4.c': [(2, 3, 4), (3, 5, 3), (3, 5, 4)], 'T.a2': [(3, 5, 5), (4, 5, 5), (3, 4, 4)],
        'T.a3': [(2, 3, 4), (4, 5, 6), (3, 4, 4)], 'N.a1': [(2, 4, 5), (4, 5, 5)],
        'N.a2': [(2, 3, 5), (4, 5, 5), (4, 5, 5)], 'N.c': [(2, 3, 5), (3, 5, 5), (3, 5, 3)]}


def total(rows, a, b, g):
    return sum(1 / (a**i * b**j * g**k) for i, j, k in rows)


print('a = %s = %.6f; a, b, g >= 1: %s; a b^2 g^2 = %s; 1/(bg) = %s = %.6f' % (a, a, min(a, b, g) >= 1, a * b**2 * g**2, 1 / (b * g), 1 / (b * g)))
for name, rows in INEQ.items():
    v = total(rows, a, b, g)
    assert v <= 1
    print('  %-5s %.6f  %s' % (name, v, 'exactly 1' if v == 1 else 'below 1'))
th = 1.69562   # the value of theta printed in D12, section 1
print('bound of Theorem B\' at r = 1, 2, 3: ' + ', '.join('%.4f' % (F(1677, 2104) * F(1677, 1000)**r) for r in (1, 2, 3)))
print('below 1/2 theta^(r+1) and below (120/149) 1.68^r for all r >= 1:', 1677 / 2104 < th / 2 and 1.677 < th and F(1677, 2104) < F(120, 149))


def feasible(tt, names):
    """Is there a pair (b, g) with a >= 1 for which all the named inequalities hold? Grid without assuming b = 2t."""
    best = None
    for ib in range(0, 9):
        bb = 2 * tt * (1 + ib * 0.0005)
        for ig in range(0, 3001):
            gg = 1 + ig * 0.00003
            aa = 1 / (tt * bb * bb * gg * gg)
            if aa < 1:
                break
            m = max(total(INEQ[n], aa, bb, gg) for n in names)
            if best is None or m < best[0]:
                best = (m, bb, gg, aa)
    return best


lo, hi = 0.594, 0.599
for _ in range(16):
    mid = (lo + hi) / 2
    if feasible(mid, INEQ)[0] <= 1 + 1e-12:
        lo = mid
    else:
        hi = mid
m, bb, gg, aa = feasible(lo, INEQ)
print('best rate of the list (grid in b and g): 1/t = %.5f, b/(2t) = %.4f, g = %.5f, a = %.5f; tight: %s'
      % (1 / lo, bb / (2 * lo), gg, aa, [n for n in INEQ if total(INEQ[n], aa, bb, gg) > 0.9995]))

lo, hi = 1.2, 1.4
for _ in range(100):
    u = (lo + hi) / 2
    lo, hi = (u, hi) if u**7 * (u * u - 1) < 4 else (lo, u)
tl, gl = 1 / u**2, u**3 / 2
print('limit: u = %.6f, rate u^2 = %.6f, t = %.6f, b = %.6f, g = %.6f, a = 1' % (u, u * u, tl, 2 * tl, gl))
for name, rows in INEQ.items():
    print('  %-5s at the limit %.6f' % (name, total(rows, 1, 2 * tl, gl)))

# Dbl(hexagon) = (3, 6, 5, -4): both copies of the hexagon opened by case I2; four terms, all empty, f = 1 each
four = [(3, 6, 5)] * 4
print('Dbl(hexagon), S1 followed by I2 in both copies: sum of weights %.6f at A\', %.6f at the limit' % (total(four, a, b, g), total(four, 1, 2 * tl, gl)))

base = '../'
for p in ('kappa-list-C/Q_largest_by_sizes.txt', 'exponential-bound/Q2_largest_by_sizes_to8.txt', 'kappa-extend/Q2_largest_by_sizes_to9.txt'):
    best, n = (0,), 0
    for line in open(base + p):
        w = line.replace(',', ' ').split()
        if len(w) < 4 or not all(q.lstrip('-').isdigit() for q in w[:4]):
            continue
        r, x, y, f = map(int, w[:4])
        n += 1
        for X, Y in ((x, y), (y, x)):
            v = abs(f) / (a**r * b**X * g**Y)
            assert v < 1
            best = max(best, (float(v), r, X, Y, f))
    print('%s: %d lines, largest ratio %s' % (p.split('/')[-1], n, best))
