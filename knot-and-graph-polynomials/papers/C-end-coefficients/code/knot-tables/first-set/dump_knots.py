# Used for: Section sec:computations, tables of knots and links.
# Build and run: see README.md of the folder code.
"""Writes one line per table knot: name | crossings | writhe | planar diagram | exponent:coefficient of V in t^(1/2).
Run inside the SageMath container (Regina computes V and the diagram; nothing of the project's own scripts is used):
  sage -python dump_knots.py OUT TABLE.csv ..."""
import sys
sys.path.insert(0, __import__("os").environ.get("REGINA_PATH", "."))
import regina
out = open(sys.argv[1], "w")
for f in sys.argv[2:]:
    for i, line in enumerate(open(f)):
        if i == 0: continue
        name, sig = line.split(",")[:2]
        L = regina.Link.fromKnotSig(sig); V = L.jones()
        co = ["%d:%s" % (e, V[e]) for e in range(V.minExp(), V.maxExp() + 1) if V[e] != 0]
        pd = ";".join(",".join(map(str, x)) for x in L.pdData())
        out.write("|".join([name, str(L.size()), str(L.writhe()), pd, " ".join(co)]) + "\n")
