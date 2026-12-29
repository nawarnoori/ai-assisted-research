# Used for: Proposition prop:values, rank 7, program A.
# Build and run: cargo build --release --offline; ./target/release/kappa7 7 0 end 1 OUT.
"""Check and summarise the output lines of kappa7. Called by merge.sh.
Usage: merge.py RANK NUMBER_OF_PARTS FILE [FILE ...]"""
import re, sys
from collections import Counter, defaultdict

RANK, PARTS, FILES = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3:]
KAPPA = [1, 1, 2, 3, 5, 8, 13]


def adjacency(edges, cuts):
    """Neighbour masks: first the edges of H, then the cuts. Cut number s is a set of points, and
    an edge is adjacent to the cut when exactly one of its ends lies in s."""
    n = len(edges)
    adj = [0] * (n + len(cuts))
    for i, s in enumerate(cuts):
        for j, (a, b) in enumerate(edges):
            if (s >> a ^ s >> b) & 1:
                adj[j] |= 1 << (n + i)
                adj[n + i] |= 1 << j
    return adj


def f(adj, left):
    """The independence polynomial at -1 of the graph on the vertex set `left`, by deleting vertices."""
    if not left:
        return 1
    v = max((v for v in range(len(adj)) if left >> v & 1), key=lambda v: bin(adj[v] & left).count("1"))
    if not adj[v] & left:
        return 0
    return f(adj, left & ~(1 << v)) - f(adj, left & ~(1 << v) & ~adj[v])


def word_is_right(word, adj):
    """Two chords must alternate in the word exactly when their vertices are adjacent."""
    ends = defaultdict(list)
    for i, c in enumerate(word):
        ends[ord(c) - ord("A")].append(i)
    if sorted(ends) != list(range(len(adj))) or any(len(e) != 2 for e in ends.values()):
        return False
    return all((adj[u] >> v & 1) == ((ends[u][0] < ends[v][0] < ends[u][1]) != (ends[u][0] < ends[v][1] < ends[u][1]))
               for u in range(len(adj)) for v in range(u))


def colours(adj):
    """A label for each vertex that does not depend on the numbering of the vertices."""
    c = [str(bin(a).count("1")) for a in adj]
    for _ in range(6):
        full = [(c[v], tuple(sorted(c[u] for u in range(len(adj)) if adj[v] >> u & 1))) for v in range(len(adj))]
        names = {x: str(i) for i, x in enumerate(sorted(set(full)))}
        c = [names[x] for x in full]
    return c


def isomorphic(a, b):
    """Search for a renaming of the vertices that carries graph a into graph b."""
    ca, cb = colours(a), colours(b)
    if sorted(ca) != sorted(cb):
        return False
    n, count, order, left = len(a), Counter(ca), [], set(range(len(a)))
    while left:
        v = max(left, key=lambda v: (sum(a[v] >> u & 1 for u in order), -count[ca[v]]))
        order.append(v)
        left.remove(v)
    image = {}

    def go(i):
        if i == n:
            return True
        v = order[i]
        for w in range(n):
            if cb[w] == ca[v] and w not in image.values() and all((a[v] >> u & 1) == (b[image[u]] >> w & 1) for u in order[:i]):
                image[v] = w
                if go(i + 1):
                    return True
                del image[v]
        return False
    return go(0)


times, cases, largest, seconds, wrong = Counter(), 0, 0, 0.0, 0
classes = defaultdict(list)   # |f| -> list of (graph, text, number of times it was found)
for name in FILES:
    for number, line in enumerate(open(name), 1):
        m = re.fullmatch(rf"rank{RANK} (\d+) cases (\d+) largest (\d+) seconds ([\d.]+) graphs (\d+)(.*) end\n", line)
        if not m or m[6].count(" | ") != int(m[5]):
            print(f"PROBLEM: line {number} of {name} is not a finished part of rank {RANK}")
            wrong += 1
            continue
        times[int(m[1])] += 1
        if times[int(m[1])] > 1:
            continue
        cases += int(m[2])
        largest = max(largest, int(m[3]))
        seconds += float(m[4])
        for text in m[6].split(" | ")[1:]:
            head, cuts, word = text.split(" ; ")
            value = int(head.split()[0])
            adj = adjacency([tuple(map(int, e)) for e in re.findall(r"\((\d+), (\d+)\)", head)], list(map(int, re.findall(r"\d+", cuts))))
            if f(adj, (1 << len(adj)) - 1) != value or not word_is_right(word, adj):
                print(f"PROBLEM: a graph of part {m[1]} does not have the stated f or chord word: {text}")
                wrong += 1
            for entry in classes[abs(value)]:
                if isomorphic(entry[0], adj):
                    entry[2] += 1
                    break
            else:
                classes[abs(value)].append([adj, text, 1])

missing = [p for p in range(PARTS) if not times[p]]
double = [p for p in times if times[p] > 1]
unknown = [p for p in times if p >= PARTS]
print(f"rank {RANK}: {PARTS - len(missing)} of {PARTS} parts are present, {len(missing)} missing, {len(double)} more than once, {len(unknown)} unknown")
if missing:
    print("missing parts:", *missing[:50], "..." if len(missing) > 50 else "")
if double:
    print("parts that appear more than once:", *sorted(double)[:50], "..." if len(double) > 50 else "")
print(f"cases examined: {cases}; processor time: {seconds / 3600:.3f} core-hours")
print(f"largest |f| found: {largest}")
print(f"graphs with |f| > {KAPPA[RANK - 1]}, up to isomorphism:", ", ".join(f"|f| = {v}: {len(classes[v])}" for v in sorted(classes)) or "none")
if classes:
    top = max(classes)
    print(f"the graphs with |f| = {top} (f, |E(H)|, number of cuts, edges of H ; cuts ; chord word):")
    for adj, text, count in classes[top]:
        print(f"  {text}   [{len(adj)} vertices, {sum(bin(a).count('1') for a in adj) // 2} edges, found {count} times]")
complete = not (missing or double or unknown or wrong)
print("COMPLETE: every part appears exactly once and all graphs pass the checks" if complete else "NOT COMPLETE: the largest value above is only a lower bound")
sys.exit(0 if complete else 1)
