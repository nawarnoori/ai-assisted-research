"""The knot diagrams K(n, S) of the paper as planar diagram codes.

The function diagram was written for the referee's test (original/D10_knots.py) and shares no
code with the program that found the braid.  A crossing is stored with its four ends in the
order bottom left, bottom right, top right, top left, which is counterclockwise.

This is a module and is not run by itself. ../verify.py uses it for the tests of Section 4
and the path in the proof of the writhe lemma.
"""
from algebra import beta


def diagram(n, S, mirror=False):
    """Build K(n, S) from bottom to top: the inserted tangle, the clasp, n twists, closure.

    The paper needs only n >= 0.  For negative n the box holds |n| letters sigma_1."""
    crossings, joins, strands, counter = [], [], [], [0]

    def new():
        counter[0] += 1
        return counter[0]

    def cup(i):
        a, b = new(), new()
        joins.append((a, b))
        strands[i:i] = [a, b]

    def cap(i):
        joins.append((strands[i], strands[i + 1]))
        del strands[i:i + 2]

    def crossing(i, sign):
        a, b, c, e = strands[i], strands[i + 1], new(), new()
        # For a positive letter the over strand goes from bottom left to top right.
        crossings.append((a, b, c, e, (sign > 0) != mirror))
        strands[i], strands[i + 1] = e, c

    cup(0)
    cup(1)                               # the two strands and the two return strands
    cup(1)                               # the cup joining strands 2 and 3
    for g in reversed(beta(S)):
        crossing(abs(g) - 1, g)
    cap(0)                               # the cap joining strands 1 and 2
    cup(2)                               # the clasp
    crossing(1, 1)
    crossing(1, 1)
    cap(0)
    for _ in range(abs(n)):
        crossing(0, -1 if n > 0 else 1)
    cap(1)
    cap(0)
    assert not strands
    return crossings, joins


def path(n, S):
    """Follow K(n, S) upwards from the bottom left end of the inserted tangle until the start is
    reached again.  Return the parts of the diagram in the order of the path and whether every
    crossing was passed twice and every cup and cap once.  The path is read from the drawing."""
    crossings, joins = diagram(n, S)
    letters = len(beta(S))
    names = ["arc 1", "arc 2", "Phi", "Phi", "cup of C", "cap of C", "arc 2", "arc 1"]
    corner = ["bottom left", "bottom right", "top right", "top left"]
    places = {}
    for i, x in enumerate(crossings):
        for j in range(4):
            places.setdefault(x[j], []).append(("crossing", i, j))
    for i, x in enumerate(joins):
        for j in range(2):
            places.setdefault(x[j], []).append(("join", i, j))
    parts, passed = [], []
    here = start = ("join", 0, 0)
    end = joins[0][0]
    while True:
        first, second = places[end]
        kind, i, j = here = second if here == first else first
        passed.append((kind, i))
        if kind == "join":
            part, out = names[i], 1 - j
            end = joins[i][out]
        else:
            out = (j + 2) % 4
            end = crossings[i][out]
            if i < letters:
                part = "Phi"
            elif i < letters + 2:
                part = "clasp " + ("down" if j >= 2 else "up")
            else:                        # the box: name the ends at which the path enters and leaves
                if i == (len(crossings) - 1 if j >= 2 else letters + 2):
                    parts.append("into box " + corner[j])
                if i == (letters + 2 if j >= 2 else len(crossings) - 1):
                    parts.append("out of box " + corner[out])
                part = None
        here = (kind, i, out)
        if part and not (parts and parts[-1] == part and part in ("Phi", "arc 1", "arc 2")):
            parts.append(part)
        if here == start:
            break
    complete = sorted(passed) == sorted(
        [("crossing", i) for i in range(len(crossings))] * 2 + [("join", i) for i in range(len(joins))])
    return parts, complete


def planar_code(crossings, joins):
    """Return the planar diagram code, the number of components and the writhe.

    Each entry [a, b, c, d] starts with the incoming end of the under strand and goes on
    counterclockwise."""
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            x = parent[x]
        return x
    for a, b in joins:
        parent[find(a)] = find(b)
    ends = {}
    for i, x in enumerate(crossings):
        for j in range(4):
            ends.setdefault(find(x[j]), []).append((i, j))
    assert all(len(v) == 2 for v in ends.values())
    todo = {(i, j) for i in range(len(crossings)) for j in range(4)}
    components = number = 0
    label, incoming = {}, set()
    while todo:
        components += 1
        current = first = min(todo)
        while True:
            number += 1
            i, j = current
            todo.discard(current)
            incoming.add(current)
            label[current] = number
            out = (i, (j + 2) % 4)
            todo.discard(out)
            pair = ends[find(crossings[i][out[1]])]
            following = pair[0] if pair[1] == out else pair[1]
            if following == first:
                label[out] = label[first]
                break
            label[out] = number + 1
            current = following
    code, writhe = [], 0
    for i, x in enumerate(crossings):
        under, over = ((1, 3), (0, 2)) if x[4] else ((0, 2), (1, 3))
        j = under[0] if (i, under[0]) in incoming else under[1]
        k = over[0] if (i, over[0]) in incoming else over[1]
        code.append([label[(i, (j + r) % 4)] for r in range(4)])
        writhe += 1 if (k - j) % 4 == 3 else -1
    # Euler characteristic: the diagram must be planar.
    faces, seen = 0, set()
    where = {}
    for i, c in enumerate(code):
        for j in range(4):
            where.setdefault(c[j], []).append((i, j))
    for start in [(i, j) for i in range(len(code)) for j in range(4)]:
        if start in seen:
            continue
        faces += 1
        current = start
        while current not in seen:
            seen.add(current)
            i, j = current
            pair = where[code[i][j]]
            other = pair[0] if pair[1] == (i, j) else pair[1]
            current = (other[0], (other[1] + 1) % 4)
    planar = faces == len(code) + 2
    return code, components, writhe, planar
