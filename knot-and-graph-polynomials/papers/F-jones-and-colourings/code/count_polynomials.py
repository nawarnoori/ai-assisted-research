"""Counts of different polynomials with d = 4 and d = 5, by class (Section 5).

For each line with d = 4 the program reads the coefficients q_j of V in powers of y = (t+1)/t and forms
u = q_2/3 modulo 3 and w = q_4 modulo 3. The theorem of Lickorish and Millett gives u != w. Statement P of the
paper says that u != -w, so that exactly one of u and w is 0. The program counts different polynomials
(number of components and first twelve coefficients) in each class (u, w) up to sign, and for d = 5 it counts
the classes (q_3/3, q_5) in the same way. It also counts the lines and polynomials with level below d.

Usage: python3 count_polynomials.py file1 [file2 ...]
"""
import sys, re, tarfile, io

below = {}          # d -> [number of lines, set of polynomials] with level < d


def lines_of(path):
    if path.endswith('.tar.gz'):
        with tarfile.open(path) as tf:
            for m in tf.getmembers():
                f = tf.extractfile(m)
                if f:
                    for ln in io.TextIOWrapper(f):
                        yield ln
    else:
        with open(path) as f:
            for ln in f:
                yield ln

seen = {4: {}, 5: {}}
nlines = {4: 0, 5: 0}
for path in sys.argv[1:]:
    for ln in lines_of(path):
        m = re.search(r'comps=(\d+) d=(\d+) .*q=\[([^\]]*)\]', ln)
        if not m:
            continue
        d = int(m.group(2))
        level = int(re.search(r'level=(\d+)', ln).group(1))
        if level < d:
            entry = below.setdefault(d, [0, set()])
            entry[0] += 1
            entry[1].add((int(m.group(1)), m.group(3)))
        if d not in (4, 5):
            continue
        q = tuple(int(x) for x in m.group(3).split(','))
        nlines[d] += 1
        seen[d][(int(m.group(1)), q)] = ln.split()[0]

def norm(a, b):
    a %= 3; b %= 3
    if (a, b) in ((2, 0), (0, 2), (2, 1), (2, 2)):
        a, b = (-a) % 3, (-b) % 3
    return (a, b)

for d, lo in ((4, 2), (5, 3)):
    cls = {}
    bad = 0
    for (comps, q), name in seen[d].items():
        if q[lo] % 3 != 0:
            bad += 1
            continue
        key = norm(q[lo] // 3, q[lo + 2])
        cls.setdefault(key, []).append(name)
    print(f"d = {d}: lines {nlines[d]}, different polynomials {len(seen[d])}, with q_{lo} not divisible by 3: {bad}")
    for key in sorted(cls):
        print(f"   class (q_{lo}/3, q_{lo+2}) = {key} up to sign: {len(cls[key])} polynomials, for example {cls[key][0]}")
for d in sorted(below):
    print(f"level < d for d = {d}: lines {below[d][0]}, different polynomials {len(below[d][1])}")
