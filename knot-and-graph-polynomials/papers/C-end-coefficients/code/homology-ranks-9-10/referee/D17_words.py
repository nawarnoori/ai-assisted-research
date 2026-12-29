# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
# Number of systems of n disjoint chords up to rotations and reflections (Burnside), against the number that program E went through.
import sys, re
from math import comb, gcd
from collections import Counter
def classes(n):
    cat = lambda k: comb(2 * k, k) // (k + 1)
    s = 0
    for k in range(2 * n):
        d = 2 * n // gcd(2 * n, k)         # order of the rotation by k points
        s += cat(n) if d == 1 else comb(n, n // 2) if d == 2 else comb(2 * n // d, n // d) if n % d == 0 else 0
    s += n * comb(n, n // 2)               # reflections whose axis meets no end of a chord
    s += n * (cat((n - 1) // 2) if n % 2 else 0)   # axis through two ends, which must be joined
    assert s % (4 * n) == 0; return s // (4 * n)
c = Counter()
for f in sys.argv[1:]:
    for l in open(f):
        m = re.search(r'size (\d+) share \d+ words (\d+)', l); c[int(m[1])] += int(m[2])
print([classes(n) for n in range(1, 10)])
for n in sorted(c): print(n, c[n], classes(n), 'equal' if c[n] == classes(n) else 'DIFFERENT')
