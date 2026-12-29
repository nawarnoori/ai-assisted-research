# Paper A uses this for a referee's recount of the counts of HOMFLY m-trivial knots. How to run it: see README.md of the paper folder.
"""Referee Y: recount of Table 6 of Paper A (number of census knots whose HOMFLY-PT polynomial is 1 modulo m).
Input: Y_candidates.txt, my own list of the knots of the Dartmouth tables whose Jones polynomial is 1 modulo some m >= 2
(lines "CAND file g name", where the name is the Dowker-Thistlethwaite code in letters).
For each knot Regina builds the diagram from that code and computes the Jones and the HOMFLY-PT polynomial; this script takes
the greatest common divisor of the coefficients of V - 1 (which must equal g of the table) and of P - 1.
Usage inside the Sage Docker image:  sage -python Y_homfly_census.py PART PARTS   (prints one line per knot)."""
import sys, re, math
sys.path.insert(0, "/work/knot-tables/pylib")
import regina
part, parts = int(sys.argv[1]), int(sys.argv[2])
TERM = re.compile(r"([+-]?)\s*(\d*)\s*([^+-]*?)\s*(?=[+-]\s|$)")
def terms(text):
    """Splits the printed form of a Laurent polynomial into (coefficient, monomial) pairs."""
    out, text = [], text.strip()
    pieces = re.split(r"\s([+-])\s", text)
    first = pieces[0]; sign = 1
    if first.startswith("-"): sign, first = -1, first[1:].strip()
    seq = [(sign, first)] + [(1 if pieces[i] == "+" else -1, pieces[i + 1].strip()) for i in range(1, len(pieces), 2)]
    for sign, body in seq:
        m = re.match(r"^(\d+)\s*(.*)$", body)
        coefficient, monomial = (int(m.group(1)), m.group(2).strip()) if m else (1, body)
        out.append((sign * coefficient, monomial))
    return out
def content_minus_one(text):
    g, constant_seen = 0, False
    for c, mono in terms(text):
        if mono == "": c -= 1; constant_seen = True
        g = math.gcd(g, abs(c))
    return g if constant_seen else math.gcd(g, 1)
# self-test of the parser on the trefoil: P - 1 has no common factor, and the unknot gives 0
assert content_minus_one("1") == 0 and content_minus_one("-x^4 + x^2 y^2 + 2 x^2") == 1 and content_minus_one("5 x^2 y - 10 y^3 + 1") == 5
lines = [l.split() for l in open("/out/Y_candidates.txt") if l.startswith("CAND")]
for index, (_, name_of_file, g, code) in enumerate(lines):
    if index % parts != part: continue
    L = regina.Link.fromDT(code)
    assert L.size() == len(code) and L.countComponents() == 1
    gv = content_minus_one(str(L.jones()))
    gp = content_minus_one(str(L.homflyAZ()))
    print(index, name_of_file, g, code, gv, gp, "JONES-MISMATCH" if gv != int(g) else "ok"); sys.stdout.flush()
