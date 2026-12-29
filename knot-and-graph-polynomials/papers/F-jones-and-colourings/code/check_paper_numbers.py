"""Compares the numbers printed in Sections 17 to 22 of the paper with the data files, a new computation and the stored outputs.

Run: python3 check_paper_numbers.py      (a few seconds; verify.py runs the same checks)
Tables 1 to 4, the printed polynomials and the braid words are read from the files in ../sections and compared with a new computation.
The counts in the text are taken from the files in ../outputs: the program builds each phrase of the paper with the
stored number in it and looks for this phrase in the paper. So a number that is changed in the paper, or an output that no longer agrees, is reported.
"""
import os
import re
from named_links import read_words, read_missing, modulo_3, matches
from temperley_lieb import analyse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")


def output(name):
    return open(os.path.join(ROOT, "outputs", name)).read()


def number(pattern, text):
    m = re.search(pattern, text, re.M | re.S)
    if m is None:
        raise ValueError("not found in the stored output: " + pattern)
    return int(m.group(1))


def letters(tex):
    """The word in the notation of Tables 3 and 4: 1\\,\\bar2\\,3 means 1 -2 3."""
    return [-int(x[4:]) if x.startswith("\\bar") else int(x) for x in re.split(r"\\,|\s+", tex.strip()) if x]


def sigma_word(tex):
    """The word of a product of sigma_i^e."""
    word = []
    for m in re.finditer(r"\\sigma_(\d)(?:\^(?:\{(-?\d+)\}|(\d)))?", tex):
        e = int(m[2] or m[3] or 1)
        word += [int(m[1]) * (1 if e > 0 else -1)] * abs(e)
    return word


def polynomial(tex):
    """A polynomial in t or x as a dictionary from exponents to coefficients."""
    tex = re.sub(r"\\begin\{align\*\}|\\end\{align\*\}|\\\\|\\bigl|\\bigr|\\cdots|[&\s().,]|\\pmod3|\\equiv.*", "", tex)
    result = {}
    for m in re.finditer(r"([+-]?)(\d*)([tx]?)(?:\^(?:\{(-?\d+)\}|(\d)))?", tex):
        if m[2] or m[3]:
            exponent = int(m[4] or m[5] or 1) if m[3] else 0
            result[exponent] = result.get(exponent, 0) + (-1 if m[1] == "-" else 1) * int(m[2] or 1)
    return result


def between(text, start, end):
    i = text.index(start) + len(start)
    return text[i:text.index(end, i)]


def tables(tex, words, say):
    names = {"T_5": (5, []), "T_6": (6, []), "Chen link": words["Chen_link"], "$C$, the closure": words["C_40_crossings"],
             "$K_{24}$": words["K24"], "$K_+$": words["K_plus"], "torus link $T(6,6)$": words["T6_6"],
             "Chen link and": words["Chen_link_and_unknot"], "$C$ and": words["C_and_unknot"],
             "$2$-parallel of the Borromean": words["Borromean_2parallel"]}
    rows = re.findall(r"^(.*?) & (\d+) & (\d+) & (\d+) & \$\((\d,\d,\d)\)\$\\\\$", between(tex, "\\label{tab:named}", "\\end{table}"), re.M)
    good = len(rows) == 10
    for name, comps, d, k, symbol in rows:
        key = max((n for n in names if name.replace("$T_", "T_").startswith(n)), key=len)
        r = analyse(*names[key], exact=False)
        good &= (r["comps"], r["d"], r["k"], r["symbol"]) == (int(comps), int(d), int(k), tuple(map(int, symbol.split(","))))
    say("Table 1 in the paper: all 10 rows equal a new computation", good)

    even = {int(l.split()[0]): list(map(int, l.split()[1:4])) for l in output("torus_links_even.txt").split("\n")[1:] if l.strip()}
    names = {"$T(8,8)$": "T8_8", "$T(7,14)$": "T7_14", "$3$-parallel": "T3_3_3parallel", "$2$-cable": "link_52_crossings",
             "the knot described": "knot_61_crossings", "$T(8,8)$ followed": "knot_77_crossings", "$T(7,7)$ with": "T7_7_core"}
    rows = re.findall(r"^(.*?) & (\d+) & (\d+) & (\d+) & (\d+) & (\d+)\\\\$", between(tex, "\\label{tab:level}", "\\end{table}"), re.M)
    good = len(rows) == 9
    for name, *values in rows:
        values = list(map(int, values))
        m = re.match(r"\$T\((14|26),\1\)\$$", name)
        if m:
            n = int(m.group(1))
            good &= values == [n * (n - 1), n] + even[n]
        else:
            n, word = words[names[max((x for x in names if name.startswith(x)), key=len)]]
            r = analyse(n, word, exact=False)
            good &= values == [len(word), r["comps"], r["d"], r["k"], r["weight"]]
    say("Table 2 in the paper: all 9 rows equal a new computation or the stored output of formula (17)", good)
    say("the statement on T(n,n) for even n up to 120", sorted(even) == list(range(2, 121, 2))
        and max(d - lev for d, k, lev in even.values()) == 3 and all(k >= d - 1 for d, k, lev in even.values())
        and "for even $n\\le120$ we computed with \\eqref{eq:torus} that $d-\\lev$ is at most $3$, and that $k\\ge d-1$" in tex)

    missing = read_missing()
    for table, label, prefix, count in ((3, "tab:knots", "KNOT_", 8), (4, "tab:later", "LATER_", 11)):
        rows = re.findall(r"^(\d+) & \$([^$]*)\$ & \$(-?\d+)\$ & (\d+) & (\d+) & (\d+)\\\\$", between(tex, "\\label{%s}" % label, "\\end{table}"), re.M)
        good = len(rows) == count
        for no, word, low, coefficients, k, det in rows:
            word = letters(word)
            r = analyse(5, word, exact=False)
            good &= (word == words[prefix + no][1] and modulo_3(r["V"]) == (int(low), coefficients) and matches(r["V"], missing[int(no)])
                     and (r["comps"], r["d"], r["k"], abs(r["c"][0])) == (1, 4, int(k), int(det)))
        say("Table %d in the paper: all %d rows equal the data and a new computation" % (table, count), good)


def printed_polynomials(tex, words, say):
    def V(name):
        return {e // 2: c for e, c in analyse(*words[name], exact=False)["V"].items()}
    corollary = between(tex, "\\label{cor:chen}", "\\end{corollary}")
    say("Corollary 1.9 in the paper: the order of the Chen link, polynomial and order of C",
        "The Chen link has $d=4$ and $k=%d$." % analyse(*words["Chen_link"], exact=False)["k"] in corollary
        and polynomial(between(corollary, "V_C=", ",\\qquad")) == V("C_40_crossings")
        and "k=%d ." % analyse(*words["C_40_crossings"], exact=False)["k"] in corollary)
    say("the printed polynomial of the Chen link", polynomial(between(tex, "The polynomial of the Chen link is\n", "Given the polynomials")) == V("Chen_link"))
    first = sigma_word(between(tex, "is the closure of the braid $(", ")^4$")) * 4
    say("the printed braid words: Chen link, K_24, E", V("Chen_link") == {e // 2: c for e, c in analyse(5, first, exact=False)["V"].items()}
        and sigma_word(between(tex, "$K_{24}$ is the closure of\n", ". For the Chen link")) == words["K24"][1]
        and letters(between(tex, "It is the closure of the braid\n\\[\n", "\\]")) == words["POWER_18"][1])
    say("Lemma 21.1 in the paper: the printed polynomial of E", polynomial(between(tex, "V_E={}&", "\\equiv{}")) == V("POWER_18"))
    r = analyse(*words["T8_8"], exact=False)
    printed = polynomial(between(tex, "V=-t^{49/2}\\bigl(", "\\bigr)"))
    say("Proposition 19.1 in the paper: the polynomial of T(8,8) and its expansion", {49 + 2 * e: -c for e, c in printed.items()} == r["V"]
        and polynomial(between(tex, "In powers of $x$ the bracket is\n\\[\n", "\\]")) == {j: -c for j, c in enumerate(r["c"][:7]) if c})


def counts(tex, say):
    text = re.sub(r"\\,|\$|\\qquad|\\quad|\s+", lambda m: " " if m.group(0).isspace() else "", tex)
    first, second = output("tests_first_family.txt"), output("tests_second_family.txt")
    cp = output("count_polynomials.txt")
    both = cp[cp.index("both families"):]
    un = output(os.path.join("further_sample", "count_polynomials.txt"))
    further, together = un.split("further sample and all words of Section 7")
    f1, f2 = (number(r"links read: (\d+)", x) for x in (first, second))
    by_d = {int(d): int(n) for d, n in re.findall(r"^d = (\d+):.*? links: (\d+)", second, re.M)}
    zero = {int(d): int(n) for d, n in re.findall(r"^d = (\d+):.*?determinant 0: (\d+)", second, re.M)}
    exact = sum(int(n) for n in re.findall(r"d - 1 exactly: (\d+)", second))
    nonzero = sum(int(n) for n in re.findall(r"c_1 not 0: (\d+)", second))
    d4, d5 = (r"d = %d: lines \d+, different polynomials (\d+)" % d for d in (4, 5))
    low = [int(n) for n in re.findall(r"level < d for d = \d+: lines \d+, different polynomials (\d+)", both)]
    rp = output("random_pairs.txt")
    anti = sum(int(n) for n in re.findall(r"^   \('anti', -?\d, \w+\) (\d+)", rp, re.M))
    pairs = sum(int(n) for n in re.findall(r"'pairs'\) (\d+)", output("three_move_pairs.txt")))
    antipairs = sum(int(n) for n in re.findall(r"'anti'\), 'pairs'\) (\d+)", output("three_move_pairs.txt")))
    mp = output("missing_polynomials.txt")
    last = mp[mp.index("the knots found by our searches"):]
    width = {w: number(r"width %d: (\d+) of" % w, last) for w in (7, 8, 9, 10)}
    left = re.search(r"mirror image: 7  numbers: \[(.*?)\]", last).group(1).split(", ")
    lines = sum(not l.startswith("#") for l in open(os.path.join(ROOT, "data", "realised_polynomials_width_10.txt")))
    search = re.findall(r"^length 22 .* part (\d+) words (\d+) knots (\d+)", output("necklace_search_22_reducible_class.txt"), re.M)
    complete = sorted(int(p) for p, w, k in search) == list(range(600))
    census = {}
    for table, d, n in re.findall(r"^(\S+)\td=(\d)\t(\d+)$", output(os.path.join("census", "counts.txt")), re.M):
        if table in ("dart_small", "own_18a", "own_19a", "dart_18n", "dart_19n"):   # dart_small: at most 17 crossings
            census[int(d)] = census.get(int(d), 0) + int(n)
    newer = output("braid_search_reducible_class.txt")
    lengths = {int(l): tuple(map(int, x)) for l, *x in re.findall(r"^letters (\d+): parts done (\d+) of (\d+), words (\d+), knots (\d+)", newer, re.M)}
    parts = [tuple(map(int, l.split())) for l in newer[newer.index("parts of the search with 24 letters"):].strip().split("\n")[1:]]
    complete &= (sorted(lengths) == list(range(6, 25, 2)) and all(done == total for done, total, w, k in lengths.values()) and [p for p, w, k in parts] == list(range(4000))
                 and (sum(w for p, w, k in parts), sum(k for p, w, k in parts)) == lengths[24][2:])
    at_22 = sum(" 22" in l or " 20" in l for l in re.findall(r"^polynomial: .*letters([ \d]*);", newer, re.M))
    listed = read_missing()
    of_width = lambda w: [n for n in left if len(listed[int(n)][1]) == w + 1]
    phrases = [
        ("words of both families", "Among the %d words of both collections" % (f1 + f2)),
        ("polynomials with d = 5", "links with d=4 and %d with d=5, where we count" % number(d5, both)),
        ("polynomials with level below d", "found %d different polynomials of links with level smaller" % sum(low)),
        ("polynomials with d = 4", "there are %d different polynomials of links with d=4" % number(d4, both)),
        ("further sample", "has %d different polynomials with d=4, none with \\rho=1, and %d with d=5" % (number(d4, further), number(d5, further))),
        ("words of the further sample", "A further sample of %d braid words" % number(r"^words: (\d+)", output(os.path.join("further_sample", "two_programs.txt")))),
        ("sample and words together", "makes %d different polynomials with d=4 and %d with d=5" % (number(d4, together), number(d5, together))),
        ("first family", "The first has %d closed braids" % f1),
        ("second family", "The second has %d words" % f2),
        ("d at least 4", "%d words have d\\ge4, and %d of these have determinant 0" % (sum(n for d, n in by_d.items() if d >= 4), sum(n for d, n in zero.items() if d >= 4))),
        ("exact exponent", "exactly d-1 in %d of the %d words" % (exact, nonzero)),
        ("random triples", "computed %d random triples" % number(r"samples: (\d+)", rp)),
        ("anti-parallel triples", "%d of them with anti-parallel strands" % anti),
        ("pairs", "this congruence for %d pairs" % pairs),
        ("lines of the data file", "contains the %d different polynomials" % lines),
        ("missing polynomials", "exactly %d allowed polynomials are not realised" % number(r"additional families.*?mirror image: (\d+)", mp)),
        ("width 7", "%d of the 180 polynomials" % width[7]),
        ("widths 8 to 10", "numbers are %d of 540, %d of 1620 and %d of 4860" % (width[8], width[9], width[10])),
        ("polynomials without a knot", "have the numbers %s and %s." % (", ".join(left[:-1]), left[-1])),
        ("widths of the open polynomials", "Number %s has width 7, numbers %s and %s have width 9, and the other four have width 10" % tuple(of_width(7) + of_width(9))),
        ("open polynomials in Remark 21.4", "The polynomials with the numbers %s and %s, multiplied" % (", ".join(left[:-1]), left[-1])),
        ("newer search with 24 letters", "With 24 letters it visited %d words, of which %d close to knots" % lengths[24][2:]),
        ("newer search with 22 letters", "it found the same %d polynomials of width at most 10" % at_22),
        ("search with 22 letters", "close to %d knots counted" % sum(int(k) for p, w, k in search)),
        ("census by d", "\\[ %s, \\] and no knot" % ",".join(str(census[d]) for d in range(6))),
        ("census total", "for all %d prime knots" % sum(census.values())),
        ("census total, second place", "contain all %d prime knots" % sum(census.values()))]
    wrong = [label for label, phrase in phrases if phrase not in text]
    say("%d phrases with counts in the paper equal the stored outputs" % len(phrases), not wrong and complete and 2 * antipairs == pairs,
        "not found: " + "; ".join(wrong) if wrong else "")


def example_with_42_crossings(tex, say):
    """The coefficients printed in Proposition 17.2 against a new computation and the output of SageMath."""
    proof = between(tex, "\\label{prop:dfive}", "\\end{proof}")
    printed = [int(x) for x in re.findall(r"c_\d&=(-?\d+)", proof)]
    again = analyse(6, EXAMPLE, exact=False)
    say("Proposition 17.2 in the paper: the link with 42 crossings, d = 5 and type (1, 2, 0), by SageMath and by a new computation",
        "crossings 42 components 6 d 5 c_0..c_6 [%s," % ", ".join(map(str, printed)) in output("d5_example.txt") and len(printed) == 6 and list(again["c"][:6]) == printed
        and (again["comps"], again["d"], again["symbol"]) == (6, 5, (1, 2, 0)))


def samples(tex, say):
    """The further sample and the census against the outputs of two programs."""
    plain = lambda s: re.sub(r"\\,|\$|\\qquad|\\quad|\s+", lambda m: " " if m.group(0).isspace() else "", s)
    # the two programs for the further sample and for the census
    both = output(os.path.join("further_sample", "two_programs.txt"))
    w = [int(x) for x in re.search(r"^words: (\d+) and (\d+); words with equal components, d, level and k: (\d+)", both, re.M).groups()]
    say("The two programs agree on every word of the further sample", w[0] == w[1] == w[2] and both.rstrip().endswith("below 5: 0"))
    recount = re.findall(r"^\w+: knots (\d+), bad 0, lines without a polynomial 0; d = 0..7: ([\d ]+)$", output(os.path.join("census", "recount.txt")), re.M)
    total = [sum(int(r.split()[d]) for k, r in recount) for d in range(8)]
    table = [int(x) for x in re.findall(r"\d+", plain(between(tex, "d=0,1,2,3,4,5$ are\n\\[", "\\]")).replace(",", " "))]
    say("The numbers of prime knots by d in the paper equal those of the second program", len(recount) == 5 and table == total[:6] and total[6:] == [0, 0]
        and "for all %d prime knots" % sum(int(k) for k, r in recount) in plain(tex))


CHEN = [-1, 2, 3, -4, 3] * 4
EXAMPLE = CHEN + [5] + CHEN + [-5]


def read_paper():
    """All sections in the order of paper.tex, with the notation of the programs: k for ord_3 and T_n for the trivial link O_n."""
    main = open(os.path.join(ROOT, "paper.tex")).read()
    tex = "\n".join(open(os.path.join(ROOT, name + ".tex")).read() for name in re.findall(r"^\\input\{(sections/[^}]*)\}", main, re.M))
    return tex.replace("\\ord_3(C)", "k").replace("\\ord_3", "k").replace("$O_", "$T_").replace("d_3=", "d=")


def check(say):
    tex = read_paper()
    words = read_words()
    tables(tex, words, say)
    printed_polynomials(tex, words, say)
    counts(tex, say)
    example_with_42_crossings(tex, say)
    samples(tex, say)


if __name__ == "__main__":
    check(lambda label, ok, detail="": print("PASS" if ok else "FAIL", label, detail))
