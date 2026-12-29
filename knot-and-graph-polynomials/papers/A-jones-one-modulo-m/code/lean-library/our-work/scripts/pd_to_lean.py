# Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
"""Turn a planar diagram code (PD code, Knot Atlas convention) into a Lean definition of a
`Diagram.PD` of the quantum-topology library, with an orientation.

    python3 pd_to_lean.py NAME 'PD[X[2, 22, 3, 21], ...]' > Name.lean-fragment

Knot Atlas convention: X[a, b, c, d] lists the four arc labels at a crossing counterclockwise,
starting from the incoming under strand; so a and c are the under strand (a in, c out), b and d
the over strand. The library numbers the four darts (c, 0..3) counterclockwise and asks that
over and under alternate, so dart i of crossing c is the end with label X[c][i], and the odd
darts are over (`PD.overOfOdd fun _ => true`). Two darts are joined by an arc when they carry
the same label. The direction: the under strand leaves at dart 2; the over strand leaves at
dart 3 when the label at dart 3 follows the label at dart 1 along the knot, else at dart 1.
"""
import re
import sys


def parse(text):
    return [list(map(int, m)) for m in re.findall(r"X\[(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\]", text)]


def main():
    name, text = sys.argv[1], sys.argv[2]
    X = parse(text)
    n = len(X)
    arcs = 2 * n
    where = {}
    for c, labels in enumerate(X):
        for i, lab in enumerate(labels):
            where.setdefault(lab, []).append((c, i))
    assert all(len(v) == 2 for v in where.values()) and len(where) == arcs
    partner = {}
    for lab, (d1, d2) in where.items():
        partner[d1] = d2
        partner[d2] = d1
    table = []
    for c in range(n):
        for i in range(4):
            pc, pi = partner[(c, i)]
            table.append(4 * pc + pi)

    def follows(a, b):  # label b comes right after label a along the knot
        return b == a % arcs + 1

    out = []
    for c, (a, b, cc, d) in enumerate(X):
        o3 = follows(b, d)
        out.extend([False, o3 is False, True, o3])
    print(f"/-- The arcs of `{name}`: the dart number `4 c + i` is joined to `{name}Table[4 c + i]`. -/")
    print(f"def {name}Table : List ℕ := {table}")
    print(f"/-- Which darts of `{name}` the strand leaves by. -/")
    print(f"def {name}Out : List Bool := [{', '.join('true' if x else 'false' for x in out)}]")
    print(f"def {name}Edge (d : Fin {n} × ZMod 4) : Fin {n} × ZMod 4 :=")
    print(f"  let j := {name}Table.getD (4 * d.1.val + d.2.val) 0")
    print(f"  (Fin.ofNat {n} (j / 4), ((j % 4 : ℕ) : ZMod 4))")


if __name__ == "__main__":
    main()
