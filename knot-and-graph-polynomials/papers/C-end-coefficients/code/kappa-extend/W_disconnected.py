# Used for: programs F and G: Theorem thm:twelve and Remark rem:thirteen.
# Build and run: see README.md of the folder code.
"""Lines of a list (rank m n f rows...) whose graph has several components and can have other class sizes than the listed ones. usage: W_disconnected.py LIST..."""
import sys
for name in sys.argv[1:]:
    for l in open(name):
        if not l[0].isdigit(): continue
        r, m, n, f, *rows = map(int, l.split()); left = list(range(n)); comps = []
        while left:
            mask = rows[left[0]]; now = []
            while True:
                more = [i for i in left if rows[i] & mask]
                if len(more) == len(now): break
                now = more
                for i in now: mask |= rows[i]
            comps.append((bin(mask).count('1'), len(now))); left = [i for i in left if i not in now]
        sizes = {(0, 0)}
        for p, q in comps: sizes = {(a + p, b + q) for a, b in sizes} | {(a + q, b + p) for a, b in sizes}
        sizes = {tuple(sorted(s)) for s in sizes}
        if len(sizes) > 1: print(f'{name}: rank {r}, listed as {m},{n}, |f| = {f}, possible sizes {sorted(sizes)}'); print('   ', l.strip())
