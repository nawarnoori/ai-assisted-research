"""Checks of the statements that are new in versions f and g of Paper A. verify.py imports this file and calls run().

Statements checked: Section 15.2 (Pagel's Proposition 13, connected sums of two knots, the 93 diagrams), Table 10,
Theorem A (span and end coefficients), Theorem C (the knots G_n, the polynomials of M), Section 1 (four different
HOMFLY-PT polynomials), Section 7.3 (the counts modulo 3), Section 8 (torus knots), hyperbolicity in Tables 9 and 10.
Diagrams and Jones polynomials are handled by diagrams.py, which was written without use of the older programs of this
folder; Regina is used for HOMFLY-PT polynomials, for unknots, for angle structures and as a second program for V.
"""
import json
import re
import subprocess
import sys
from collections import Counter
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import glued_knots  # noqa: E402
from diagrams import (S_diagram, alexander, braid, change, content, flip, from_pd, g, jones, link_R, minus1, mirror,  # noqa: E402
                      mul, power, span, to_pd, writhe)

ONE = {0: 1}
LETTERS = {"Q_4'": "$Q_4'$", "Q_5": "$Q_5$", "M": "$M$"}
CENSUS_NAMES = {"a": "14nh_08463", "b": "15nh_010865", "c": "16nh_0267000", "d": "16nh_0910128", "e": "17nh_2646527",
                "f": "17nh_2887784"}
FOUR = ("17nh_1956596", "19nh_026709103", "19nh_089725130", "19nh_093843735")


def listed(items):
    items = [str(x) for x in items]
    return items[0] if len(items) == 1 else ", ".join(items[:-1]) + " and " + items[-1]


def polynomial(F):
    """A Laurent polynomial {power: coefficient} as LaTeX text, one string for each term."""
    out = []
    for k in sorted(F):
        size = "" if abs(F[k]) == 1 and k else str(abs(F[k]))
        out.append(("-" if F[k] < 0 else "+") + size + ("" if k == 0 else "t" if k == 1 else f"t^{{{k}}}"))
    return out


def two_variables(text):
    """Regina's homflyAZ text, written in x and y, as {(power of a, power of z): coefficient}.

    In Regina's convention x is 1/a and y is z, so the power of x is stored with the opposite sign."""
    out = {}
    for term in text.replace(" - ", " + -").split(" + "):
        value, powers = 1, {"x": 0, "y": 0}
        for factor in term.split():
            if factor[0] == "-" and factor[1:] and not factor[1:].isdigit():
                value, factor = -value, factor[1:]
            if re.fullmatch(r"-?\d+", factor):
                value *= int(factor)
            else:
                name, _, exponent = factor.partition("^")
                powers[name] = int(exponent or 1)
        key = -powers["x"], powers["y"]
        out[key] = out.get(key, 0) + value
    return {k: c for k, c in out.items() if c}


def run(check, regina, is_unknot, strict_angles, paper_text, skip):
    """Makes all checks and returns the blocks of paper.tex which this file computes. The function skip(text, files) reports
    checks that need tables made by other people, which are not included."""
    data = ROOT / "outputs/version-f"
    stored = (data / "codes.json").exists()
    if stored:
        codes = json.loads((data / "codes.json").read_text())
    else:                                            # the codes can be made again from the signatures that the paper prints
        codes = json.loads(subprocess.run([sys.executable, str(HERE / "read_codes.py"), str(Path(regina.__file__).parents[1])],
                                          check=True, capture_output=True, text=True).stdout)
    glued = json.loads((data / "glued.json").read_text())
    simplified = json.loads((data / "simplified.json").read_text())
    blocks = {}

    def link(D):
        return regina.Link.fromPD([[edge + 1 for edge in crossing] for crossing in to_pd(D)])

    def regina_jones(D):
        """V by Regina, which writes it in x = t^(1/2)."""
        value = link(D).jones()
        return {k // 2: int(str(value[k])) for k in range(value.minExp(), value.maxExp() + 1) if str(value[k]) != "0"}

    def P(D):
        return two_variables(str(link(D).homflyAZ()))

    # The printed signatures give the stored codes.
    printed = dict(re.findall(r"^\(?([\w]+)\)? +(?:\d\dnh_\d+  )?([a-zA-Z][\w+-]{25,})$", paper_text, re.M))
    known = {name: name for name in codes if "nh_" in name} | {f"outside {i}": str(i) for i in range(1, 90)}
    known |= {letter: letter for letter in CENSUS_NAMES}
    same = [codes[name] == [list(x) for x in regina.Link.fromSig(printed[label]).pdData()]
            for name, label in known.items() if label in printed and not (len(label) == 1 and name.startswith("outside"))]
    if stored:
        check(f"the stored planar diagram codes are those of {len(same)} signatures printed in the paper", all(same) and len(same) > 100)
    else:
        skip(f"the stored planar diagram codes are those of the {len(same)} signatures printed in the paper; read_codes.py made the codes again "
             "from these signatures", ["version-f/codes.json"])
    K = {name: from_pd(code) for name, code in codes.items() if name != "braids"}
    V = {name: jones(D) for name, D in K.items()}
    check(f"both programs give the same Jones polynomial for these {len(K)} diagrams", all(regina_jones(D) == V[n] for n, D in K.items()))

    blocks["figure 1"] = (data / "figure-1.tex").read_text().strip()     # draw_figure.py checked it against the code
    printed_code = re.search(r"BEGIN GENERATED pd 17nh_1956596\n(.*?)% END", paper_text, re.S).group(1)
    check("the code from which Figure 1 was drawn is the printed one",
          json.loads((data / "figure-1-code.json").read_text()) == [list(map(int, x)) for x in re.findall(r"\[(\d+),(\d+),(\d+),(\d+)\]", printed_code)])

    # Section 1: mutants.
    pairs = {name: P(K[name]) for name in FOUR}
    images = {tuple(sorted(p.items())) for p in pairs.values()} | {tuple(sorted(((-x, y), c) for (x, y), c in p.items())) for p in pairs.values()}
    check("the four knots for 5 and their mirror images have 8 different HOMFLY-PT polynomials", len(images) == 8)
    check("the mirror image has the polynomial P(1/a, z) in this notation", P(mirror(K[FOUR[0]])) == {(-x, y): c for (x, y), c in pairs[FOUR[0]].items()})
    alternating = [1, 1, 2, 3, 7, 18, 41, 123, 367, 1288, 4878, 19536, 85263, 379799, 1769979, 8400285, 40619385]
    others = [0, 0, 0, 0, 0, 3, 8, 42, 185, 888, 5110, 27436, 168030, 1008906, 6283414, 39866181, 253511073]
    check("Thistlethwaite's Table 3 (copied by hand) adds up to 352152252 up to 19 crossings and to 1701935 up to 16, and his numbers of "
          "non-alternating knots with 17 to 19 crossings are the hyperbolic and satellite ones of the census",
          sum(alternating + others) == 352152252 and sum(alternating[:14] + others[:14]) == 1701935
          and others[14:] == [6283385 + 29, 39866095 + 86, 253510828 + 245])

    # Section 15.2: the 93 diagrams.
    names = list(FOUR) + [f"outside {i}" for i in range(1, 90)]
    crossings = sum(len(K[n]) for n in names)
    one_change = [(n, i) for n in names for i in range(len(K[n])) if jones(change(K[n], [i])) == ONE]
    check(f"in the 93 diagrams of knots for 5 none of the {crossings} single crossing changes gives V = 1", not one_change and len(names) == 93)
    against = Counter()
    good = True
    for n in names:
        for i in range(len(K[n])):
            if jones(S_diagram(K[n], i)) == ONE:
                against[n] += 1
                linking = link_R(K[n], i)
                good &= abs(linking) == 4 and g({k - 3 * linking: c for k, c in V[n].items()}) == 1
                signs = linking
    check(f"smoothing one crossing against the orientation gives V = 1 only for {dict(against)}, with linking number {signs} and W not 1 modulo anything",
          good and against == {"outside 77": 10, "outside 78": 10} and signs == -4)

    # Section 15.2: Pagel's Proposition 13 and connected sums.
    first, second = V["13nh_0546"], V["16nh_0186985"]
    check("g = 2 for 13nh_0546, g = 4 for 16nh_0186985, and g = 8 for the sum of four copies of the first and two of the second",
          (g(first), g(second), g(mul(power(first, 4), power(second, 2)))) == (2, 4, 8))
    coprime = [any(gcd(x, y) == 1 for i, x in enumerate(q) for y in q[i + 1:])
               for q in ([c // m for c in minus1(W).values()] for W, m in ((first, 2), (second, 4)))]
    check("in both cases (V - 1)/g has two coprime coefficients, as Pagel's Proposition 19 assumes", all(coprime))
    check("for each 6-trivial knot K of Table 9 the sum K # K is 6-trivial", all(g(power(V[f"six {i}"], 2)) % 6 == 0 for i in range(1, 5)))
    one, two = V["18nh_03297906"], V["18nh_06987234"]
    check("18nh_03297906 and 18nh_06987234: the Jones polynomials add up to 2, both are symmetric, the sum has 36 crossings and g = 16",
          {k: one.get(k, 0) + two.get(k, 0) for k in {**one, **two} if one.get(k, 0) + two.get(k, 0)} == {0: 2}
          and flip(one) == one and flip(two) == two and g(mul(one, two)) == 16 and len(K["18nh_03297906"]) + len(K["18nh_06987234"]) == 36)
    one, two = V["19nh_089725130"], V["outside 30"]
    check("19nh_089725130 and knot 30 of Table 3 with the printed codes: the polynomials add up to 2, 39 crossings, g = 25; five copies: 195, g = 125",
          {k: one.get(k, 0) + two.get(k, 0) for k in {**one, **two} if one.get(k, 0) + two.get(k, 0)} == {0: 2}
          and g(mul(one, two)) == 25 and g(power(mul(one, two), 5)) == 125 and len(K["19nh_089725130"]) + len(K["outside 30"]) == 39)
    check("with one of these two knots replaced by its mirror image the sum is not 25-trivial", g(mul(flip(one), two)) % 25 != 0)
    check("16nh_0258007 and the mirror image of 16nh_0267000: 32 crossings, g = 9", g(mul(V["16nh_0258007"], flip(V["16nh_0267000"]))) == 9)
    search = (data / "connected_sums.txt").read_text()
    smallest = {int(q): (int(n), x, y) for q, n, x, y in re.findall(r"modulus (\d+): .*?: \[\((\d+), \"?'?(.*?)'?\"?, \"?'?(.*?)'?\"?, \d+\)", search)}
    print("facts: smallest sums of two knots in the search", smallest)
    check("in the output of the search the smallest sums for 8, 9, 16, 25 have 30, 32, 36 and 39 crossings",
          [smallest[q][0] for q in (8, 9, 16, 25)] == [30, 32, 36, 39])

    # Table 10.
    D = glued_knots.pieces(codes)
    bases = {2: "12nh_229", 3: "12nh_509", 4: "15nh_015386", 5: "17nh_1956596", 6: "six 1"}
    census_file = ROOT / "outputs/knot-tables/moduli/rust_upto16.csv"
    copies_of = dict(line.split(",", 1) for line in census_file.read_text().splitlines()) if census_file.exists() else None
    if copies_of is None:
        skip("the Jones polynomials of 12nh_229, 12nh_509 and 15nh_015386 are those of the census computation; Table 10 is computed with the formula "
             "1 - m t f(t) that the paper gives for them", ["knot-tables/moduli/rust_upto16.csv"])
    values = {}
    for m, name in bases.items():
        if name in V:
            values[m] = (len(K[name]), V[name])
        elif copies_of is None:
            values[m] = (int(name[:2]), {0: 1} | {k + 1: -m * c for k, c in enumerate((1, -2, 3, -4, 4, -4, 3, -2, 1))})
        else:
            low, numbers = copies_of[name].split(",")[-1].split("|")
            values[m] = (int(name[:2]), {int(low) + i: int(c) for i, c in enumerate(numbers.split()) if int(c)})
    check("the knots whose copies are used have g = 2, 3, 4, 5, 6 and 12, 12, 15, 17, 23 crossings",
          [(g(W), n) for n, W in values.values()] == [(2, 12), (3, 12), (4, 15), (5, 17), (6, 23)])

    def copies(modulus):
        best = None
        for n, W in values.values():
            product = ONE
            for count in range(1, 41):
                product = mul(product, W)
                if g(product) % modulus == 0:
                    best = min(best or (count * n, count), (count * n, count))
                    break
                if all(modulus % p == 0 and g(W) % p for p in (2, 3, 5) if modulus % p == 0):
                    break
        return best

    rows, fewer_sum, fewer_glued, no_sum, angles, by_regina = [], [], [], [], [], []
    for modulus, parts in glued_knots.TABLE.items():
        entry, small = from_pd(glued[str(modulus)]["pd"]), from_pd(simplified[str(modulus)])
        W = jones(entry)
        rebuilt = len(entry) > 100 or to_pd(glued_knots.build(modulus, D)) == to_pd(entry)
        good = rebuilt and glued[str(modulus)]["pieces"] == list(parts) and g(W) == modulus and W != ONE and jones(small) == W
        if len(entry) < 500:
            good &= regina_jones(entry) == W
            by_regina.append(modulus)
        check(f"glued knot for {modulus} from {', '.join(parts)}: {len(entry)} crossings, {len(small)} after simplification, g = {modulus}", good)
        if len(entry) < 70 and strict_angles(link(entry)):   # the larger ones take too long
            angles.append(modulus)
        best = copies(modulus)
        text = "none" if best is None else f"{best[0]} ({best[1]} cop{'y' if best[1] == 1 else 'ies'})"
        shown = [LETTERS.get(x, f"\\textsf{{{x}}}") for x in parts]
        shown = (shown[0] + "; " + ", ".join(shown[1:]) if parts[0] == "M" else ", ".join(shown))
        rows.append(f"{modulus} & {len(entry)} & {len(small)} & {text} & {shown}{' (Thm.~' + chr(92) + 'ref{thm:gluingV})' if parts[0] == 'c' else ''} \\\\")
        (no_sum if best is None else fewer_sum if best[0] < len(small) else fewer_glued).append(modulus)
    blocks["table_compare"] = "\n".join(rows)
    math = lambda numbers: listed(f"${n}$" for n in numbers)
    blocks["compare_summary"] = (
        f"For $6$ this is one copy of the knot of Table~\\ref{{tab:six}}. Copies of one knot have fewer crossings than the glued knot for the moduli "
        f"{math(fewer_sum)}; the glued knot has fewer for {math(fewer_glued)}; and for {math(no_sum)} no sum of copies of one of these knots is trivial.")
    print("facts: glued knots with a strict angle structure:", angles, "| V also by Regina:", by_regina)
    key = []
    for letter, name in CENSUS_NAMES.items():
        check(f"the piece {letter} is the knot {name} and its marked crossings are unknotting or satisfy (*)",
              (letter in "bc" and jones(S_diagram(K[letter], glued_knots.AGAINST[letter])) == ONE
               and is_unknot(link(S_diagram(K[letter], glued_knots.AGAINST[letter])))) if letter in "bc" else
              all(is_unknot(link(change(K[letter], s))) for s in subsets(glued_knots.UNKNOTTING[letter])))
        key.append(f"{letter}  {name}  {printed[letter]}")
    check("changing the marked crossing of Q_4' gives the unknot, and g = 4", is_unknot(link(change(K["Q_4'"], [17]))) and g(V["Q_4'"]) == 4)
    signature = re.search(r"^Q_4' +from 18nh_14071042\n +(\S+)$", paper_text, re.M).group(1)
    if stored:
        check("the printed signature of Q_4' gives the stored code", codes["Q_4'"] == [list(x) for x in regina.Link.fromSig(signature).pdData()])
    else:
        skip("the printed signature of Q_4' gives the stored code", ["version-f/codes.json"])
    verbatim = lambda lines: "\\begin{verbatim}\n" + "\n".join(lines) + "\n\\end{verbatim}"
    blocks["compare_key"] = verbatim(key + ["Q_4'  from 18nh_14071042", "   " + signature])
    blocks["sums signatures"] = verbatim([f"{name}  {printed[name]}" for name in ("16nh_0258007", "18nh_06987234")])
    six = [i for i in range(1, 5) if strict_angles(link(K[f"six {i}"]))]
    check(f"the complements of the knots {six} of Table 9 have strict angle structures, tested in fractions", six == [1, 2, 3, 4])

    # Theorem A.
    B = braid(codes["braids"]["beta"])
    W = jones(B)
    low, high = min(W), max(W)
    check(f"Theorem A: {len(B)} crossings, writhe {writhe(B)}, powers of t from {low} to {high}, end coefficients {W[low]} and {W[high]}, g = {g(W)}",
          (len(B), writhe(B), low, high, W[low], W[high], g(W)) == (171, 3, -49, 55, 93750, 31250, 5) and high - low + 2 == 106)

    # Theorem C.
    M, marked = K["M"], glued_knots.UNKNOTTING["M"]
    F, Pm = V["M"], P(M)
    trefoil = glued_knots.TREFOIL[1]
    at_one = {}
    for (_, z), c in Pm.items():
        at_one[z] = at_one.get(z, 0) + c
    degree = max(z for _, z in Pm)
    check("the marked crossings of M are positive and the seven changes give the unknot",
          [M[i][0] for i in marked] == [1, 1, 1] and all(is_unknot(link(change(M, s))) for s in subsets(marked)))
    check(f"V_M - 1 has span {span(minus1(F))}, V_trefoil - 1 has span {span(trefoil)}, their quotient has span 14 and content 1",
          span(minus1(F)) == 18 and span(trefoil) == 4 and content(minus1(F)) == 1)
    check(f"P_M(1, z) = 1 and the degree of P_M in z is {degree}", {z: c for z, c in at_one.items() if c} == ONE)
    check("the degree of P_trefoil - 1 in z is 2, and P_trefoil = 2a^2 - a^4 + a^2 z^2", P(braid([1, 1, 1], 2)) == {(2, 0): 2, (4, 0): -1, (2, 2): 1})
    terms = polynomial(F)
    lines, line = [], "V_M={}&"
    for number, term in enumerate(terms):
        line += term if number else term.lstrip("+")
        if number in (7, 15):
            lines.append(line + "\\\\")
            line = "&"
    blocks["poly M"] = "\n".join(lines + [line + ","])
    spans, first_knots = {}, {}
    for m, name in ((2, "a"), (3, "e"), (4, "Q_4'"), (5, "Q_5")):
        start = D[name]
        expected, spans[m] = minus1(jones(start if start[glued_knots.UNKNOTTING[name][0]][0] > 0 else mirror(start))), []
        for n in (1, 2, 3):
            entry = glued[f"G_{n} for {m}"]
            G = from_pd(entry["pd"])
            quotient_times = mul(expected, minus1(F))
            W = jones(G)
            exact = mul(minus1(W), trefoil) == quotient_times
            expected = minus1(W)
            spans[m].append(span(expected))
            first_knots[m, n] = len(G)
            changes = [change(G, s) for s in subsets([entry["c2"], entry["c3"]])]
            good = exact and g(W) == m and all(jones(X) == ONE for X in changes)
            extra = ""
            if m < 5:
                good &= all(is_unknot(link(X)) for X in changes[:2]) and alexander(G) == ONE
                extra = "; Regina finds the unknot after each change, Alexander polynomial 1"
            check(f"G_{n} for {m}: {len(G)} crossings, V - 1 = q^{n}(V_K - 1), g = {m}, span {spans[m][-1]}, V = 1 after changing c2, c3 or both{extra}", good)
    check("the span grows by 14 in each step", all(b - a == 14 for s in spans.values() for a, b in zip(s, s[1:])))
    large = (data / "large_knot.txt").read_text()
    unknots = re.findall(r"^changing (c[23]): 0 crossings left", large, re.M)
    minor = re.search(r"^Alexander polynomial from (\d+) primes: the minor is \['-?1\*t\^\d+'\]$", large, re.M)
    check("stored output of large_knot.py: the Alexander polynomial of G_1 for 5 is 1, and changing c2 or c3 gives the unknot",
          minor is not None and unknots == ["c2", "c3"])
    second = (ROOT / "programs/second/family5_output.txt").read_text()
    parts = {(int(m), int(n)): body for m, n, body in re.findall(r"^m (\d) G(\d) (.*?)(?=^m |\Z)", second, re.M | re.S)}
    check("stored output of the second reader's program: all 12 knots G_n become the unknot after changing c2, c3 or both, and pass the test of the "
          "Alexander polynomial; 17nh_1956596 fails it", len(parts) == 12 and "(sign,k): set()" in second.splitlines()[0]
          and all(body.count("unknot (0 crossings)") == 3 and re.match(rf"{first_knots[key]} crossings; .*\(sign,k\): \{{\(-?1, \d+\)\}}", body)
                  for key, body in parts.items()))
    sizes = lambda m: listed(f"${first_knots[m, n]}$" for n in (1, 2, 3))
    text = ["\\begin{itemize}",
            "\\item For $m=2$, $3$ and $4$ we started with the pieces \\textsf{a}, \\textsf{e} and $Q_4'$ of Table~\\ref{tab:compare}. The diagrams have "
            f"{sizes(2)} crossings for $m=2$, {sizes(3)} for $m=3$, and {sizes(4)} for $m=4$. The formula \\eqref{{eq:family}} for $V$ holds, $m$ is the largest "
            "modulus, Regina finds the unknot after the change of $c_2$ and after the change of $c_3$, and the Alexander polynomial, computed from the diagram, is $1$.",
            f"\\item For $m=5$ we started with the mirror image of $Q_5$. The diagrams have {sizes(5)} crossings. The formula for $V$ holds, $5$ is the largest modulus, "
            "and Regina finds the unknot after the change of $c_2$, of $c_3$, or of both. For $G_1$ the Alexander polynomial, computed exactly from the diagram, is $1$. "
            "For $G_2$ and $G_3$ we computed its values at three random points modulo the prime $2^{61}-1$. They are those of a polynomial $\\pm t^k$, as they must be if the "
            "Alexander polynomial is $1$; this is evidence and not a proof. For these two knots the statement rests on the proof above.",
            "\\end{itemize}"]
    blocks["family_checks"] = "\n".join(text)
    print("facts: crossings of G_n for m", first_knots, "spans", spans, "degree of P_M in z", degree)

    # Section 7.3: connected sums modulo 3.
    start = set()
    for text in (data / "polynomials_modulo_3.txt").read_text().splitlines():
        if not text.startswith("#"):
            low, digits = text.split()
            start.add((int(low), digits))
    check(f"the stored set of polynomials modulo 3 has {len(start)} elements of width at most 10", len(start) == 6018 and all(len(d) <= 11 for _, d in start))
    values = {(low, tuple(map(int, digits))) for low, digits in start}
    check("it contains the mirror images", all((-(low + len(d) - 1), d[::-1]) in values for low, d in values))
    todo = list(values)
    while todo:
        fresh = set()
        by_width = {}
        for low, d in values:
            by_width.setdefault(len(d) - 1, []).append((low, d))
        for low, d in todo:
            for width in range(0, 11 - (len(d) - 1)):
                for low2, d2 in by_width.get(width, ()):
                    bottom, top = low + low2, low + low2 + len(d) + len(d2) - 2
                    if bottom < -45 or top > 45:
                        continue
                    product = [0] * (len(d) + len(d2) - 1)
                    for i, x in enumerate(d):
                        if x:
                            for j, y in enumerate(d2):
                                product[i + j] += x * y
                    new = (bottom, tuple(c % 3 for c in product))
                    if new not in values:
                        fresh.add(new)
        values |= fresh
        todo = list(fresh)
    exact = Counter((low, low + len(d) - 1) for low, d in values)
    counts = {w: [sum(n for (low, high), n in exact.items() if low >= a and high <= a + w) for a in range(-30, 14)] for w in range(7, 11)}
    log = (ROOT / "outputs/check-outputs/jones_modulo_3_windows_with_families_17_and_joins.txt").read_text()
    recorded = {int(w): [int(n) for n in re.findall(r"\(-?\d+, (\d+)\)", row)] for w, row in re.findall(r"width (\d+): counts by a: (\[.*\])", log)}
    check(f"the rule for connected sums gives {len(values)} polynomials and the recorded counts for all ranges", len(values) == 14451 and counts == recorded)
    missing = sorted({a % 18 for a, n in zip(range(-30, 14), counts[7]) if n < 10})
    full = sorted({a % 18 for a, n in zip(range(-30, 14), counts[8]) if n == 30})
    check(f"width 8: 30 polynomials exactly for a = {full} modulo 18, otherwise 28 or 29",
          full == [1, 2, 4, 5, 6, 8, 9, 12, 16] and set(counts[8]) == {28, 29, 30}
          and all((n == 30) == (a % 18 in full) for a, n in zip(range(-30, 14), counts[8])))
    check(f"width 7: 10 polynomials except 9 for a = {missing} modulo 18; widths 9 and 10: at most 89 and 267",
          missing == [0, 11, 14, 15] and set(counts[7]) == {9, 10} and max(counts[9]) == 89 and max(counts[10]) == 267)

    # Section 8: the torus knots T(p, p-1).
    good = True
    for p in (5, 7, 11, 13):
        W = torus(p, p - 1)
        folded = Counter()
        for k, c in W.items():
            folded[k % p] += c
        good &= {k: c % p for k, c in folded.items() if c % p} == ONE and g(W) % p != 0
    check("the formula of Jones for torus knots gives V = 1 modulo (p, t^p - 1) but not modulo p for T(p, p-1), p = 5, 7, 11, 13", good)
    check("the same formula gives the Jones polynomials of the closed braids for T(3, 2), T(4, 3) and T(5, 4)",
          all(jones(braid(list(range(1, q)) * p, q)) == torus(p, q) for p, q in ((3, 2), (4, 3), (5, 4))))
    blocks["facts"] = {"angles": angles, "by_regina": by_regina, "degree": degree, "spans": spans, "crossings": first_knots}
    return blocks


def subsets(places):
    return [[x for bit, x in enumerate(places) if number >> bit & 1] for number in sorted(range(1, 1 << len(places)), key=lambda n: bin(n).count("1"))]


def torus(p, q):
    """V of the positive torus knot: t^((p-1)(q-1)/2) (1 - t^(p+1) - t^(q+1) + t^(p+q)) / (1 - t^2)."""
    from diagrams import div
    top = Counter({0: 1})
    for k, c in ((p + 1, -1), (q + 1, -1), (p + q, 1)):
        top[k] += c
    shift = (p - 1) * (q - 1) // 2
    return {k + shift: c for k, c in div({k: c for k, c in top.items() if c}, {0: 1, 2: -1}).items()}
