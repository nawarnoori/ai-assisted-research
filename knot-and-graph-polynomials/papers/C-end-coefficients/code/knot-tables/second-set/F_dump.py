# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""sage -python F_dump.py OUT TABLE.csv...  name, drawing (Regina planar diagram code), and Regina's V, for comparison only."""
import sys
sys.path.insert(0, __import__("os").environ.get("REGINA_PATH", "."))
import regina
with open(sys.argv[1], "w") as out:
    for f in sys.argv[2:]:
        for line in open(f).read().split("\n")[1:]:
            if not line: continue
            name, sig = line.split(",")[:2]
            L = regina.Link.fromKnotSig(sig); V = L.jones()
            cs = [int(str(V[e])) for e in range(V.minExp(), V.maxExp() + 1) if V[e] != 0]
            out.write(name + " " + str(L.size()) + " " + " ".join(str(a) for x in L.pdData() for a in x) + " | " + " ".join(map(str, cs)) + "\n")
