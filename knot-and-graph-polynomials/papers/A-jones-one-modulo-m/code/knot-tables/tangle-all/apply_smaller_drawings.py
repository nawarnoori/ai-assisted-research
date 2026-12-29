# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Put the seven smaller drawings found by referee U into the two registries of knots for 5.

Every new drawing is checked first: it has the stated size and one component; its Jones polynomial, computed by Regina and
by the Python bracket of tangles.py, is 1 modulo 5, is not 1, and is that of the old drawing or its mirror image; SnapPy finds
an isometry between the two complements, and the canonical decompositions of the complements are the same, so
the knots are equal up to mirror image. Nothing is written if one check fails.
Run from knot-tables with a Python that has SnapPy 3.3.2 and Regina 7.4.1:
    PYTHON -I tangle-all/apply_smaller_drawings.py
Input: ../check-outputs/settle-2026-12-24/U_9_smaller_drawings.txt and the registries as they were before
(tangle-all/new_knots_all_tangles_before_referee_U.csv, twist/all-lengths/twisted_knots_before_referee_U.csv).
"""
import os
import sys

sys.path[:0] = [os.path.abspath("tangle-all")]
import regina
import snappy
import tangles as T


def jones(link):
    values = link.jones()                            # in the square root of t; for a knot the odd powers are 0
    found = {e // 2: int(str(values[e])) for e in range(values.minExp(), values.maxExp() + 1) if values[e] != 0}
    assert all(e % 2 == 0 for e in range(values.minExp(), values.maxExp() + 1) if values[e] != 0)
    return found


def shape(link):
    for attempt in range(300):
        space = regina.SnapPeaTriangulation(link.complement())
        if attempt:
            space.randomise()
        if space.solutionType() == regina.SnapPeaTriangulation.Solution.Geometric:
            return regina.Triangulation3(space.canonise()).isoSig()
    raise RuntimeError("no geometric triangulation found")


def exterior(link):
    return snappy.Link([list(x) for x in link.pdData()]).exterior()


def isometric(a, b):
    for _ in range(50):
        try:
            return a.is_isometric_to(b)
        except RuntimeError:
            a.randomize()
            b.randomize()
    return None


def mirror(V):
    return {-e: a for e, a in V.items()}


new = {}
for line in open("../check-outputs/settle-2026-12-24/U_9_smaller_drawings.txt"):
    f = line.split()
    if "->" in f:
        new[f[1]] = (int(f[2]), int(f[4]), f[-1])
assert len(new) == 7
FILES = {"tangle-all/new_knots_all_tangles": (1, 2, lambda f: f[3].split(":")[0]),
         "twist/all-lengths/twisted_knots": (2, 3, lambda f: f[0])}
texts, done = {}, set()
for name, (size_at, signature_at, seed_of) in FILES.items():
    out = []
    for line in open(name + "_before_referee_U.csv"):
        f = line.rstrip("\n").split(",")
        if line.startswith("#") or seed_of(f) not in new:
            out.append(line)
            continue
        seed = seed_of(f)
        before, after, signature = new[seed]
        old_link, link = regina.Link.fromKnotSig(f[signature_at]), regina.Link.fromKnotSig(signature)
        V, W = jones(old_link), jones(link)
        own = {e: a for e, a in T.jones(T.decode(signature)[0]).items() if a}
        rest = dict(W)
        rest[0] = rest.get(0, 0) - 1
        checks = {"sizes": int(f[size_at]) == old_link.size() == before and link.size() == after == before - 1,
                  "one component": link.countComponents() == 1,
                  "same Jones polynomial": W in (V, mirror(V)),
                  "second program agrees": own in (W, mirror(W)),
                  "1 modulo 5, not 1": any(rest.values()) and all(a % 5 == 0 for a in rest.values()),
                  "isometric complements": isometric(exterior(old_link), exterior(link)) is True,
                  "same canonical decomposition": shape(old_link) == shape(link)}
        print(seed, before, "->", after, checks, signature, flush=True)
        assert all(checks.values()), seed
        f[size_at], f[signature_at] = str(after), signature
        out.append(",".join(f) + "\n")
        assert seed not in done
        done.add(seed)
    if "tangles" in name:
        head = [x for x in out if x.startswith("#")]
        out = head + ["# The drawings of five knots were replaced by smaller ones on 25 December 2026 by tangle-all/apply_smaller_drawings.py\n",
                      "# (found by referee U); before that: new_knots_all_tangles_before_referee_U.csv. Do not run update_registry.py again.\n"
                      ] + [x for x in out if not x.startswith("#")]
    texts[name] = "".join(out)
assert done == set(new)
for name, text in texts.items():
    open(name + ".csv", "w").write(text)
print("all seven drawings confirmed, both registries written")
