# Used for: Theorem thm:betti, genus 10 and 11, and freeness for genus 9.
# Build and run: see README.md of the folder code.
"""Check and summarise the output lines of betti9. Called by merge.sh.
Usage: merge.py RANK SIZES NUMBER_OF_PARTS FILE [FILE ...]
With the environment variable BETTI_LIST=FILE the graphs with the largest b for each pair of class sizes are written to FILE, one per line
in the format that D11_homology reads, so that their homology can be computed again by another program."""
import os, re, sys
from collections import Counter

RANK, SIZES, PARTS, FILES = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), sys.argv[4:]
NAME = f"rank{RANK} sizes {SIZES}"
COLUMNS = ["graphs", "max|f|", "max b", "b>|f|", "max b there", "sev.degrees", "most degrees", "contractible", "not free", "not wedge", "wide"]
MAXIMA = {1, 2, 4, 6}
FIB = [0, 1]
while len(FIB) < 30:
    FIB.append(FIB[-1] + FIB[-2])


def f(adj, left):
    """The signed number of independent sets inside the vertex set `left`, by deleting vertices."""
    if not left:
        return 1
    v = min((v for v in range(len(adj)) if left >> v & 1), key=lambda v: bin(adj[v] & left).count("1"))
    if not adj[v] & left:
        return 0
    u = (adj[v] & left).bit_length() - 1
    without = left & ~(1 << u)
    return f(adj, without) - f(adj, without & ~adj[u])


def rank2(rows):
    pivots = {}
    for x in rows:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def is_right(n, rows, value):
    """The graph is reduced, has the right rank, every vertex has two neighbours or more, and |f| is the stated value."""
    m = len(rows)
    columns = [sum(1 << i for i, x in enumerate(rows) if x >> e & 1) for e in range(n)]
    for family in (rows, columns):
        if any(bin(x).count("1") < 2 for x in family) or any(i != j and not x & ~y for i, x in enumerate(family) for j, y in enumerate(family)):
            return False
    adj = [c << n for c in columns] + rows
    return rank2(rows) == RANK and abs(f(adj, (1 << n + m) - 1)) == value


times, seconds, nodes, wrong, table, top, bad, longest = Counter(), Counter(), 0, 0, {}, {}, set(), 0.0
for name in FILES:
    for number, line in enumerate(open(name), 1):
        head = re.match(re.escape(NAME) + r" part (\d+) size (\d+) share \d+ words \d+ nodes (\d+) graphs (\d+) seconds ([\d.]+)", line)
        fields = line[:-5].split(" | ")[1:] if line.endswith(" end\n") else None
        rows = [x for x in fields or [] if x.startswith("T ")]
        if not head or fields is None or sum(int(x.split()[2]) for x in rows) != int(head[4]):
            print(f"PROBLEM: line {number} of {name} is not a finished part of the search {NAME}: {line[:90]!r}")
            wrong += 1
            continue
        part, n = int(head[1]), int(head[2])
        times[part] += 1
        if times[part] > 1:
            continue
        nodes += int(head[3])
        seconds[n] += float(head[5])
        longest = max(longest, float(head[5]))
        for x in rows:
            m, *new = map(int, x.split()[1:])
            old = table.setdefault((n, m), [0] * len(new))
            table[n, m] = [max(a, b) if i in MAXIMA else a + b for i, (a, b) in enumerate(zip(old, new))]
        for x in fields:
            if x.startswith("G "):
                w = x.split()
                b = int(w[4][2:])
                key = (int(w[1]), int(w[2]))
                if b > top.get(key, (-1,))[0]:
                    top[key] = (b, set())
                if b == top[key][0]:
                    top[key][1].add(x[2:])
            elif x.startswith("X "):
                bad.add(x[2:])

missing = [p for p in range(PARTS) if not times[p]]
double = [p for p in times if times[p] > 1]
unknown = [p for p in times if p >= PARTS]
print(f"{NAME}: {PARTS - len(missing)} of {PARTS} parts are present, {len(missing)} missing, {len(double)} more than once, {len(unknown)} unknown")
if missing:
    print("missing parts:", *missing[:50], "..." if len(missing) > 50 else "")
if double:
    print("parts that appear more than once:", *sorted(double)[:50], "..." if len(double) > 50 else "")
print(f"nodes of the search: {nodes}; processor time: {sum(seconds.values()) / 3600:.3f} core-hours, longest part {longest:.1f} s")
print("core-seconds by size of the smaller class:", ", ".join(f"{n}: {seconds[n]:.0f}" for n in sorted(seconds)))
print("classes ", *(f"{c:>12}" for c in COLUMNS))
for (n, m), t in sorted(table.items()):
    print(f"{n:3} {m:3}  ", *(f"{x:12}" for x in t))
total = [max((t[i] for t in table.values()), default=0) if i in MAXIMA else sum(t[i] for t in table.values()) for i in range(len(COLUMNS))]
print("all     ", *(f"{x:12}" for x in total))
print(f"F_{RANK + 1} = {FIB[RANK + 1]}; largest b if the smaller class has at most s vertices:", ", ".join(f"s={s}: {max(t[2] for (n, _), t in table.items() if n <= s)}" for s in sorted({n for n, _ in table})))
for key, (b, graphs) in sorted(top.items()):
    for x in graphs:
        w = x.split()
        if b != table[key][2] or not is_right(key[0], list(map(int, x.split(" rows ")[1].split())), int(w[2][2:])):
            print(f"PROBLEM: a printed graph does not pass the checks: {x}")
            wrong += 1
    print(f"example of largest b, classes {key[0]} {key[1]} ({len(graphs)} printed, repeats possible): {min(graphs)}")
if os.environ.get("BETTI_LIST"):
    with open(os.environ["BETTI_LIST"], "w") as out:
        for key, (b, graphs) in sorted(top.items()):
            for x in sorted(graphs):
                w = x.split()
                print(RANK, w[0], w[1], *w[2:], file=out)
print(f"graphs not certified as contractible or a wedge of spheres: {len(bad)} different lines")
for x in sorted(bad)[:200]:
    print("  not certified:", x)
complete = not (missing or double or unknown or wrong)
print("COMPLETE: every part appears exactly once and with these arguments, and all printed graphs pass the checks" if complete else "NOT COMPLETE: the table above may lack graphs")
sys.exit(0 if complete else 1)
