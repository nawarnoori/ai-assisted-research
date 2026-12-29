"""Families of links for the tests of Theorem 1.1 (Section 7).

Each output line is "name TYPE letters..." in the input format of jones_near_minus_one.rs.
Usage: python3 generate_links.py FAMILY SEED COUNT
The families are sums, cubes, torus, cables, pretzel, plat and platmix.
The commands of the paper are in reproduce_counts.sh.
"""
import random, sys

def shift(word, k):
    return [g + k if g > 0 else g - k for g in word]

def inv(word):
    return [-g for g in reversed(word)]

def parallel(n, word, r, twists):
    """r-parallel of a braid on n strands; twists[i] full or half twists on band i (in generators of the band)."""
    out = []
    for g in word:
        i = abs(g); s = 1 if g > 0 else -1
        # band i (strands r(i-1)+1..ri) crosses band i+1
        base = r * (i - 1)
        for a in range(r):          # a-th strand of the right band
            for b in range(r):      # moves across the r strands of the left band
                out.append(s * (base + r + a - b))
    for i, tw in enumerate(twists):
        base = r * i
        for _ in range(abs(tw)):
            for j in range(1, r):
                out.append((base + j) * (1 if tw > 0 else -1))
    return n * r, out

PIECES = [
    (2, [1, 1, 1]), (2, [-1, -1, -1]), (2, [1] * 6), (2, [-1] * 6), (2, [1] * 9), (2, [1] * 12), (2, [1] * 3 + [1] * 0),
    (3, [1, 2] * 3), (3, [-1, -2] * 3), (3, [1, 2] * 6), (3, [1, 1, 1, 2, 2, 2]), (3, [1, 1, 1, -2, -2, -2]),
    (3, [1, 1, 1, 2, -1, -1, -1, 2]), (4, [1, 1, 2, -1, -3, 2, -3]), (3, [1, -2, 1, -2, 1, -2, 1, 1, 1]),
    (4, [1, 2, 3] * 4), (3, [1, 1, 1, 2, 1, 1, 1, 2]), (2, [1] * 15), (3, [1, 2, 2, 2, 1, 2, 2, 2]),
    (4, [1, 1, 1, 2, 2, 2, 3, 3, 3]), (4, [1, 2, 3, 1, 2, 3, 1, 1, 1]), (3, [1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2]),
]

def fam_sums(rng, count):
    for c in range(count):
        k = rng.randint(3, 6)
        n = 0; word = []
        tags = []
        for j in range(k):
            pn, pw = rng.choice(PIECES)
            if rng.random() < 0.3:
                pw = [-g for g in pw]
            if j == 0:
                word = list(pw); n = pn
            elif rng.random() < 0.7:   # connected sum: share one strand
                word += shift(pw, n - 1); n += pn - 1; tags.append('#')
            else:                      # split union
                word += shift(pw, n); n += pn; tags.append('u')
        if n > 9:
            continue
        extra = rng.choice([0, 0, 1, 2, 3])
        for _ in range(extra):         # insert a few letters anywhere: no longer a sum
            pos = rng.randint(0, len(word))
            g = rng.randint(1, n - 1) * rng.choice([1, -1])
            word.insert(pos, g)
        yield "sum%d_%d_x%d" % (SEED, c, extra), "%d" % n, word

def fam_cubes(rng, count):
    for c in range(count):
        n = rng.randint(5, 8)
        word = []
        for _ in range(rng.randint(4, 12)):
            g = [rng.randint(1, n - 1) * rng.choice([1, -1]) for _ in range(rng.randint(0, 3))]
            i = rng.randint(1, n - 1); s = rng.choice([1, -1])
            word += g + [s * i] * 3 + inv(g)
        yield "cubes%d_%d" % (SEED, c), "%d" % n, word

def fam_torus(rng, count):
    for n in range(3, 10):
        for m in range(1, 3 * n + 1):
            if n == 9 and m > 18:
                continue
            base = list(range(1, n)) * m
            yield "T%d_%d" % (n, m), "%d" % n, base
            w2 = base + [g for i in range(1, n) for g in [i] * 3]
            yield "T%d_%d_cubes" % (n, m), "%d" % n, w2
            w3 = base + [-(n - 1)] * 3 + [1, 1, 1]
            yield "T%d_%d_mixcubes" % (n, m), "%d" % n, w3

def fam_cables(rng, count):
    for c in range(count):
        r = rng.choice([2, 2, 2, 3])
        n = rng.randint(2, 4) if r == 2 else rng.randint(2, 3)
        ln = rng.randint(2, 8 if r == 2 else 5)
        if rng.random() < 0.5:
            word = [rng.randint(1, n - 1) * rng.choice([1, -1]) for _ in range(ln)]
        else:
            word = []
            while len(word) < ln:
                i = rng.randint(1, n - 1); s = rng.choice([1, -1])
                word += [s * i] * rng.choice([1, 2, 3])
        tw = [rng.randint(-4, 4) for _ in range(n)]
        nn, w = parallel(n, word, r, tw)
        yield "cable%d_r%d" % (c, r), "%d" % nn, w

def fam_pretzel(rng, count):
    for c in range(count):
        m = rng.randint(5, 8)
        mode = rng.random()
        cols = [3 * rng.choice([-4, -3, -2, -1, 1, 2, 3, 4]) for _ in range(m)]
        if mode < 0.25:            # force determinant 0 by pairs p, -p
            cols = []
            while len(cols) + 1 < m:
                p = 3 * rng.choice([1, 2, 3]); cols += [p, -p]
            if len(cols) < m:
                cols.append(0)
            rng.shuffle(cols)
        elif mode < 0.4:           # one or two columns not divisible by 3
            for _ in range(rng.choice([1, 2])):
                cols[rng.randrange(m)] = rng.choice([-5, -4, -2, -1, 1, 2, 4, 5])
        elif mode < 0.5:           # some columns 0
            cols[rng.randrange(m)] = 0
        word = []
        for i, p in enumerate(cols):
            word += [(2 * i + 1) * (1 if p > 0 else -1)] * abs(p)
        yield "pretzel%d_%s" % (c, "_".join(str(p) for p in cols)), "Z%d" % (2 * m), word

def fam_plat(rng, count, mix=False):
    for c in range(count):
        n = rng.choice([10, 12, 14, 16])
        word = []
        for _ in range(rng.randint(4, 10)):
            g = [rng.randint(1, n - 1) * rng.choice([1, -1]) for _ in range(rng.randint(0, 3))]
            i = rng.randint(1, n - 1); s = rng.choice([1, -1])
            word += g + [s * i] * 3 + inv(g)
        if mix:
            # multiply by a braid that maps the plat to itself only up to 3-colourings: extra sixth powers
            for _ in range(rng.randint(1, 3)):
                i = rng.randint(1, n - 1); s = rng.choice([1, -1])
                word += [s * i] * rng.choice([6, 9])
        yield ("platmix%d" if mix else "plat%d") % c, rng.choice(["P%d", "P%d", "C%d"]) % n, word

if __name__ == "__main__":
    fam, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    SEED = seed
    rng = random.Random(seed)
    gen = {"sums": fam_sums, "cubes": fam_cubes, "torus": fam_torus, "cables": fam_cables,
           "pretzel": fam_pretzel, "plat": fam_plat}.get(fam)
    it = fam_plat(rng, count, True) if fam == "platmix" else gen(rng, count)
    for name, ty, word in it:
        print(name, ty, " ".join(str(g) for g in word))
