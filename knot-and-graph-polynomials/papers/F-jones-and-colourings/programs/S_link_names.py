"""Compares Sakuma's links K(alpha,beta) with torus links and with two links of the Thistlethwaite link table.
Needs SnapPy (which contains the table) and Regina 7.4 (import regina first).

K(alpha,beta) is the parallel of the Hopf link whose two bands have alpha and beta half twists.
Regina's signature of a diagram determines the diagram up to relabelling, reflection, rotation and reversal of
components. The program walks through diagrams that are connected by Reidemeister moves until the two links have a
diagram with the same signature. So a result "same link" is exact: the links are equal up to mirror image and up to
the orientations of the components. If no common diagram is found, nothing is claimed."""
import regina, snappy

def from_snappy(L):
    return regina.Link.fromPD([tuple(x + 1 for x in c) for c in L.PD_code(min_strand_index=0)])

def closed_braid(word):
    return from_snappy(snappy.Link(braid_closure=word))

def K(a, b):
    "The Hopf link is the closure of s1 s1; each strand is doubled, then the half twists are added."
    return closed_braid([2, 1, 3, 2] * 2 + [1 if a > 0 else -1] * abs(a) + [3 if b > 0 else -3] * abs(b))

def reachable(link, extra, limit=20000):
    "Signatures of diagrams that Reidemeister moves reach, with at most `extra` additional crossings on the way."
    found = set()
    def visit(sig, diagram):
        found.add(sig)
        return len(found) >= limit
    link.rewrite(extra, 1, visit)
    return found

def compare(name1, link1, name2, link2):
    a, b = regina.Link(link1), regina.Link(link2)
    a.simplify(); b.simplify()
    text = f"{name1} ({a.size()} crossings after simplification) and {name2} ({b.size()})"
    for extra in (0, 1, 2):
        common = reachable(a, extra) & reachable(b, extra)
        if common:
            print(text, ": same link, common diagram", min(common, key=lambda s: (len(s), s)))
            return
    print(text, ": no common diagram found")

table = {n: from_snappy(snappy.Link(n)) for n in ("L12n1998", "L14n63006")}
T36, T44 = closed_braid([1, 2] * 6), closed_braid([1, 2, 3] * 4)
print("SnapPy", snappy.__version__, " Regina", regina.versionString())
print("the table diagram of L12n1998 and the closed braid (s1 s2)^6 are the same diagram:", table["L12n1998"].sig() == T36.sig())
compare("L12n1998", table["L12n1998"], "T(3,6)", T36)
compare("K(1,4)", K(1, 4), "T(3,6)", T36)
compare("K(2,2)", K(2, 2), "T(4,4)", T44)
compare("L14n63006", table["L14n63006"], "K(2,-4)", K(2, -4))
compare("control: K(1,-8)", K(1, -8), "K(2,-4)", K(2, -4))
compare("control: K(2,2)", K(2, 2), "T(3,6)", T36)
