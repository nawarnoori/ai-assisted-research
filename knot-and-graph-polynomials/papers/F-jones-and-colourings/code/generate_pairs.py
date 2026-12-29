"""Pairs of links that differ by one 3-move, for testing Theorem 1.4 with d = 5, 6, 7 (Section 7).

The program reads output files of jones_near_minus_one.rs together with their word files, picks braid
closures with d = 5, 6, 7, and writes for each chosen link L the line of L and lines of links L' made by
inserting a cube of one generator at a random place of the word.
 - "par": the generator i < n acts between two strands of the braid; both strands run upwards (parallel).
 - "anti": the generator n acts between the last strand of the braid and the arc that closes it, which runs
   downwards (anti-parallel). It may be conjugated by a short braid that keeps the two groups of
   strands apart, so that the move happens between other pairs of arcs as well.
Usage: python3 generate_pairs.py SEED PER_GROUP out1 words1 [out2 words2 ...]
"""
import sys, re, random, collections
seed, per = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
files = sys.argv[3:]
groups = collections.defaultdict(list)
for fo, fw in zip(files[0::2], files[1::2]):
    words = {}
    for l in open(fw):
        p = l.split()
        if p: words[p[0]] = p[1:]
    for l in open(fo):
        m = re.match(r"(\S+) type=B(\d+) .* d=(\d+) .* level=(\d+)", l)
        if not m: continue
        name, n, d, level = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))
        if d not in (5, 6, 7) or n > 8: continue
        groups[(fo, d, level < d)].append((name, n, [int(g) for g in words[name][1:]]))
count = 0
for key in sorted(groups):
    lst = groups[key]
    rng.shuffle(lst)
    for name, n, word in lst[:per]:
        base = "B%d_%s" % (count, name); count += 1
        print(base, n, " ".join(str(g) for g in word))
        for kind in ("par", "par", "anti", "anti"):
            pos = rng.randint(0, len(word)); s = rng.choice([1, -1])
            if kind == "par":
                ins = [s * rng.randint(1, n - 1)] * 3
            else:
                allowed = [g for g in range(1, 2 * n - 1) if g != n]
                h = [rng.choice(allowed) * rng.choice([1, -1]) for _ in range(rng.choice([0, 0, 1, 2, 3]))]
                ins = h + [s * n] * 3 + [-g for g in reversed(h)]
            w2 = word[:pos] + ins + word[pos:]
            print("%s__%s%d" % (base, kind, rng.randint(0, 10**6)), n, " ".join(str(g) for g in w2))
