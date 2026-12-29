# Paper A uses this for test (e), plats. How to run it: see README.md of the paper folder.
"""Check hit lines of plat-collisions with Regina, which shares no code with the search.

    sage -python plats/verify_hits.py HITS_FILE PRIME HOW_MANY

For each of the first HOW_MANY lines "HIT PRIME w1 | w2" of the file, the script draws the
knot that the pair promises: the braid word  s2 s4 w2^-1 w1  on six strands, closed by the
three cups (1,2), (3,4), (5,6) below and the same three caps above. It hands the drawing to
Regina as a planar diagram code and asks for the Jones polynomial. The promise is that this
polynomial is plus or minus a single power of t modulo PRIME. The script prints the word,
the number of crossings before and after Regina's simplification, the polynomial modulo
PRIME, whether it is a single power, and whether it is a single power over the integers
(in which case the knot proves nothing).
"""
import sys
sys.path.insert(0, "/work/pylib")
import regina

def plat_pd(word):
    """Planar diagram code of the plat closure. `word` lists the letters from the top of
    the drawing downwards; letter i > 0 crosses strands i, i+1 with the strand that goes
    from bottom left to top right on top, and -i is the opposite crossing."""
    parent = {}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    def new_segment():
        s = len(parent); parent[s] = s; return s
    current = []
    for _ in range(3):
        s = new_segment(); current += [s, s]
    crossings = []   # for each crossing: segments at bottom left, bottom right, top right, top left, and the sign
    for letter in reversed(word):
        i = abs(letter) - 1
        top_left, top_right = new_segment(), new_segment()
        crossings.append(([current[i], current[i + 1], top_right, top_left], letter > 0))
        current[i], current[i + 1] = top_left, top_right
    for k in (0, 2, 4):
        parent[find(current[k])] = find(current[k + 1])
    corners = [([find(s) for s in c], positive) for c, positive in crossings]
    # Where each segment ends: a list of (crossing, corner).
    ends = {}
    for index, (c, _) in enumerate(corners):
        for corner, s in enumerate(c):
            ends.setdefault(s, []).append((index, corner))
    if any(len(e) != 2 for e in ends.values()):
        return None   # a kink joins a crossing to itself in a way this simple builder does not handle
    # Walk along the knot, numbering the segments in the order met.
    label, under_entry = {}, {}
    index, corner = 0, 0
    segment = corners[0][0][0]
    steps = 0
    while True:
        # We arrive at (index, corner) along `segment` and leave by the opposite corner.
        steps += 1
        label[(segment, steps)] = steps
        positive = corners[index][1]
        under_corners = (1, 3) if positive else (0, 2)
        if corner in under_corners:
            under_entry[index] = (corner, steps)
        out_corner = (corner + 2) % 4
        out_segment = corners[index][0][out_corner]
        a, b = ends[out_segment]
        nxt = b if a == (index, out_corner) else a
        arrive = (index, corner, steps, out_corner)
        yield_record.append(arrive)
        index, corner, segment = nxt[0], nxt[1], out_segment
        if (index, corner) == (0, 0):
            break
        if steps > 4 * len(corners):
            return None
    return steps

yield_record = []

def plat_pd_code(word):
    """Runs the walk above and turns its record into a planar diagram code, or None if the
    closure has more than one component or the builder cannot handle the drawing."""
    global yield_record
    yield_record = []
    n = len(word)
    steps = plat_pd(word)
    if steps != 2 * n:
        return None
    # Edge k is the piece walked between passage k and passage k + 1; passage k arrives on
    # edge k - 1 (edge 2n for k = 1) and leaves on edge k.
    slot = {}
    under = {}
    for index, corner, step, out_corner in yield_record:
        arrive_edge = step - 1 if step > 1 else 2 * n
        slot[(index, corner)] = arrive_edge
        slot[(index, out_corner)] = step
    pd = []
    for index in range(n):
        positive = word[::-1][index] > 0
        under_corners = (1, 3) if positive else (0, 2)
        entry = None
        for i2, corner, step, out_corner in yield_record:
            if i2 == index and corner in under_corners:
                entry = corner
        if entry is None:
            return None
        pd.append([slot[(index, (entry + k) % 4)] for k in range(4)])
    return pd

def inverse(word):
    return [-x for x in reversed(word)]

def jones(link):
    """Regina's Jones polynomial as {power of sqrt(t): coefficient}."""
    poly = link.jones()
    return {e: int(str(poly[e])) for e in range(poly.minExp(), poly.maxExp() + 1) if int(str(poly[e])) != 0}

def main():
    path, prime, how_many = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    done = good = 0
    for line in open(path):
        parts = line.split()
        if not parts or parts[0] != "HIT" or int(parts[1]) != prime:
            continue
        bar = parts.index("|")
        w1 = [int(x) for x in parts[2:bar]]; w2 = [int(x) for x in parts[bar + 1:]]
        word = [2, 4] + inverse(w2) + w1
        pd = plat_pd_code(word)
        if pd is None:
            print("skipped (not one component, or a drawing the builder does not handle):", word); continue
        link = regina.Link.fromPD(pd)
        if link is None or link.countComponents() != 1:
            print("skipped (Regina does not read it as a knot):", word); continue
        before = link.size()
        v = jones(link)
        reduced = {e: c % prime for e, c in v.items() if c % prime}
        link.intelligentSimplify()
        single = len(reduced) == 1
        exact_single = len(v) == 1
        done += 1; good += single
        print("word %s: %d crossings, %d after simplifying; V modulo %d: %s; single power modulo %d: %s; single power over the integers: %s; signature %s" % (
            " ".join(map(str, word)), before, link.size(), prime, sorted(reduced.items()), prime, single, exact_single, link.knotSig()))
        if done >= how_many:
            break
    print("checked %d knots for the prime %d; %d have a single power" % (done, prime, good))

main()
