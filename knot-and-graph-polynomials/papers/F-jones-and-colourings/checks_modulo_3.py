"""Checks of the results for p = 3 that come from the earlier draft on the Jones polynomial modulo 3 (Sections 17 to 22 of the paper).

verify.py calls run(). Needed: numpy. The checks on many links also need the Rust compiler rustc; without it they are reported as SKIPPED.
The programs are in the folder code, the data in data and the stored outputs in outputs. Large files are written only to a temporary folder.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

os.environ.setdefault("OMP_NUM_THREADS", "1")
HERE = os.path.dirname(os.path.abspath(__file__))
CODE = os.path.join(HERE, "code")
CORES = 2


def named(words, name):
    n, w = words[name]
    return analyse(n, w, exact=False)


def check_named_links():
    words = read_words()
    c40 = named(words, "C_40_crossings")
    printed = {18: 1, 20: 1, 22: 1, 29: 4, 31: 4, 36: 5}
    report("C, the closure of (s1 s2 s3 s4)^10: 5 components, d = 4, order 9, level 4",
           (c40["comps"], c40["d"], c40["k"], c40["weight"]) == (5, 4, 9, 4))
    report("C: V = t^18 + t^20 + t^22 + 4t^29 + 4t^31 + 5t^36", c40["V"] == {2 * e: c for e, c in printed.items()})
    for name, k in (("Chen_link", 7), ("K24", 5), ("K_plus", 5), ("K_minus", 6), ("T6_6", 5)):
        r = named(words, name)
        report("%s: d = 4, order %d, type (0, 1, 0)" % (name, k), (r["d"], r["k"], r["symbol"]) == (4, k, (0, 1, 0)))
    report("the braids (s1^-1 s2 s3 s4^-1 s3)^4 and (3.1) of Bakshi et al. close to links with the same polynomial",
           analyse(5, [-1, 2, 3, -4, 3] * 4)["V"] == named(words, "Chen_link")["V"])
    four = [analyse(6, []), named(words, "Chen_link_and_unknot"), named(words, "C_and_unknot"), named(words, "Borromean_2parallel")]
    report("O_6, Chen link with an unknot, C with an unknot, 2-parallel of the Borromean rings: d = 5, types (1,0,0), (0,1,0), (0,1,0), (1,2,0)",
           [r["d"] for r in four] == [5] * 4 and [r["symbol"] for r in four] == [(1, 0, 0), (0, 1, 0), (0, 1, 0), (1, 2, 0)])
    t88 = named(words, "T8_8")
    inner = [1, 0, 1, 0, 1, 0, 1, 0, 1, 6, 1, 6, 1, 6, 1, 6, 14, 6, 14, 6, 14, 14, 14, 14]
    report("T(8,8): 8 components, d = 6, order 5, level 5", (t88["comps"], t88["d"], t88["k"], t88["weight"]) == (8, 6, 5, 5))
    report("T(8,8): the printed polynomial", t88["V"] == {49 + 2 * j: -c for j, c in enumerate(inner) if c})
    report("T(8,8): the bracket is 1680x^3 - 20160x^4 + 122192x^5 - 490208x^6 + ...",
           [-c for c in t88["c"][:7]] == [0, 0, 0, 1680, -20160, 122192, -490208])
    knot = named(words, "knot_61_crossings")
    report("the knot with 61 crossings: d = 6, order 5, level 5, determinant 3645",
           (knot["comps"], knot["d"], knot["k"], knot["weight"], abs(knot["c"][0])) == (1, 6, 5, 5, 3645))
    missing = read_missing()
    for name in words:
        if name.startswith(("KNOT_", "LATER_")):
            number = int(name.split("_")[1])
            r = named(words, name)
            report("%s: a knot, d = 4, order %d, V modulo 3 is polynomial %d up to t^18" % (name, missing[number][2], number),
                   (r["comps"], r["d"], r["k"]) == (1, 4, missing[number][2]) and matches(r["V"], missing[number])
                   and classical_values_hold(r["V"]))


def check_missing_polynomials():
    e = named(read_words(), "POWER_18")
    integers = dict(zip(range(5, 19), (3, -6, 12, -15, 15, -12, 6, 0, -6, 9, -9, 6, -3, 1)))
    report("Lemma 21.1: a knot with V = t^18 modulo 3, and its printed polynomial",
           e["comps"] == 1 and e["V"] == {2 * j: c for j, c in integers.items() if c})
    r = missing_polynomials.compute()
    number = {p: n for n, p in r["listed"].items()}
    report("the 26 missing polynomials of width 7 to 10, computed again from data/realised_polynomials_width_10.txt",
           r["tables_allowed"] and len(number) == 26 and r["missing_tables"] == set(number))
    left = sorted(number.get(p, 0) for p in r["missing_all"])
    report("polynomials without a known knot: 2, 6, 10, 16, 17, 20, 23", left == [2, 6, 10, 16, 17, 20, 23])
    counts = [sum(len(r["allowed"][w, a] & r["all"]) for a in range(18)) for w in (7, 8, 9, 10)]
    nine = [a for a in range(18) if len(r["allowed"][7, a] & r["all"]) < 10]
    report("Corollary 21.3: 178 of 180 at width 7, exceptions a = 0, 11; 536, 1610, 4836 at widths 8, 9, 10",
           counts == [178, 536, 1610, 4836] and nine == [0, 11])


def check_newer_search():
    """The polynomials found by the complete search of Remark 21.4 are computed again from one word each."""
    text = open(os.path.join(HERE, "outputs", "braid_search_reducible_class.txt")).read()
    rows = re.findall(r"^polynomial: lowest power (\d+) modulo 18, coefficients (\d+); letters [ \d]+; word ([-\d ]+)$", text, re.M)
    listed = {standard(low, digits): n for n, (low, digits, *rest) in read_missing().items()}
    good, numbers = "different polynomials of width at most 10: %d\n" % len(rows) in text, []
    for low, digits, word in rows:
        r = analyse(5, [int(x) for x in word.split()], exact=False)
        good &= (r["comps"], r["d"], r["k"]) == (1, 4, 4) and standard(*modulo_3(r["V"])) == (int(low), digits)
        numbers.append(listed.get((int(low), digits), 0))
    report("Remark 21.4: the 11 polynomials of the search up to 24 letters, computed again; they contain numbers 3, 5, 8, 13, 18, 26 and none of the open ones",
           good and len(rows) == 11 and sorted(n for n in numbers if n) == [3, 5, 8, 13, 18, 26])


def check_files():
    """The data files and the stored outputs are unchanged (data/CHECKSUMS.txt), and no line of the largest table is missing."""
    bad = []
    for line in open(os.path.join(HERE, "data", "CHECKSUMS.txt")):
        if not line.startswith("#"):
            digest, name = line.split()
            path = os.path.join(HERE, name)
            if not os.path.exists(path) or hashlib.sha256(open(path, "rb").read()).hexdigest() != digest:
                bad.append(name)
    report("the data files and stored outputs have the recorded checksums", not bad, "changed: " + ", ".join(bad) if bad else "")
    lines = [l for l in open(os.path.join(HERE, "data", "realised_polynomials_width_10.txt")) if not l.startswith("#")]
    report("data/realised_polynomials_width_10.txt has 5501 different polynomials", len(lines) == 5501 == len({tuple(l.split()[:2]) for l in lines}))


def attempt(check, *arguments):
    """Runs one group of checks. An error inside it is reported as FAIL, and the other groups still run."""
    try:
        check(*arguments)
    except Exception as error:
        report("%s stopped with an error" % check.__name__, False, "%s: %s" % (type(error).__name__, error))


def check_sharpness():
    ok = True
    for d in range(1, 7):
        word = [i for i in range(1, d) for _ in range(3)] + [d] * 9
        r = analyse(d + 1, word, exact=False)
        ok &= r["d"] == d and v3(r["c"][1]) == d - 1
    report("d - 1 trefoils and T(2,9), d = 1..6: 3^(d-1) is the exact power of 3 in c_1", ok)


def check_random_pairs(count):
    with Pool(CORES) as pool:
        rows = pool.map(random_pairs.one, [(k, 900000 + k) for k in range(count)], chunksize=4)
    bad = 0
    for r in rows:
        d = r["d"]
        fine = (r["parity_ok"] and r["identity_ok"] and r["d1"] == d and r["dinf"] >= d - 1
                and r["diff_weight"] >= min(d + 1, -(-(d - 1) // 2) + 4))
        bad += not fine
    kinds = sum(r["kind"] == "anti" for r in rows)
    report("Corollary 8.5 and Lemma 7.1 on %d random pairs, exact integers" % count, bad == 0,
           "%d with anti-parallel strands, d from %d to %d, failures %d" % (kinds, min(r["d"] for r in rows), max(r["d"] for r in rows), bad))


def run(args, **kw):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kw).stdout


def check_many_links(folder):
    if not shutil.which("rustc"):
        report("3^(d-1) divides c_1, on several thousand links", None, "rustc not found")
        report("Corollary 8.5 on pairs with d = 5, 6, 7", None, "rustc not found")
        return
    binary = os.path.join(folder, "jones")
    run(["rustc", "-O", "-o", binary, os.path.join(CODE, "jones_near_minus_one.rs")])
    outs, both = [], []
    for family, count in (("sums", 1500), ("cubes", 1200), ("cables", 1000), ("pretzel", 600), ("plat", 300)):
        words, out = os.path.join(folder, family + ".words"), os.path.join(folder, family + ".out")
        with open(words, "w") as f:
            f.write(run([sys.executable, os.path.join(CODE, "generate_links.py"), family, "101", str(count)]))
        with open(words) as f, open(out, "w") as g:
            g.write(run([binary, str(CORES)], stdin=f))
        outs.append(out)
        both += [out, words]
    text = run([sys.executable, os.path.join(CODE, "analyse_links.py")] + outs)
    links = int(re.search(r"links read: (\d+)", text).group(1))
    high = sum(int(m) for d, m in re.findall(r"^d = (\d+):.*? links: (\d+)", text, re.M) if int(d) >= 4)
    report("3^(d-1) divides c_1, and V in J_4 for d >= 4", "failures: 0" in text and links > 3000,
           "%d links, %d with d >= 4, Rust program" % (links, high))
    pairs, out = os.path.join(folder, "pairs.words"), os.path.join(folder, "pairs.out")
    with open(pairs, "w") as f:
        f.write(run([sys.executable, os.path.join(CODE, "generate_pairs.py"), "5", "12"] + both))
    with open(pairs) as f, open(out, "w") as g:
        g.write(run([binary, str(CORES)], stdin=f))
    text = run([sys.executable, os.path.join(CODE, "check_pairs.py"), out])
    count = sum(int(m) for m in re.findall(r"'pairs'\) (\d+)", text))
    report("Corollary 8.5, in the weaker form modulo J_6, for d = 5, 6, 7", "failures: 0" in text and count >= 100, "%d pairs, Rust program" % count)


def check_formulas():
    text = run([sys.executable, os.path.join(CODE, "torus_links.py"), "even", "20"])
    table = {int(l.split()[0]): [int(x) for x in l.split()] for l in text.strip().split("\n")[1:]}
    report("closed formula: T(8,8) has d, order, level = 6, 5, 5 and T(14,14) has 12, 11, 11",
           table[8][1:4] == [6, 5, 5] and table[14][1:4] == [12, 11, 11])
    text = run([sys.executable, os.path.join(CODE, "complete_graphs.py")])
    report("the graph statement fails for K6 (d = 4, level 3)", "K6: d = 4, level of V_G = 3, FAILS" in text)


def run_all(verify):
    """All checks of this file. The programs in code are imported here, so that a missing numpy is reported and does not stop verify.py."""
    global report
    report = verify.report
    try:
        import numpy
    except ImportError:
        report("the results for p = 3 from the earlier draft", None, "numpy not found")
        return
    sys.path.insert(0, CODE)
    global read_words, read_missing, matches, classical_values_hold, modulo_3, standard, analyse, v3, random_pairs, missing_polynomials, Pool
    from multiprocessing import Pool
    from named_links import read_words, read_missing, matches, classical_values_hold, modulo_3
    from summarise_braid_search import standard
    from temperley_lieb import analyse, v3
    import random_pairs
    import missing_polynomials
    import check_paper_numbers
    attempt(check_files)
    attempt(check_named_links)
    attempt(check_missing_polynomials)
    attempt(check_newer_search)
    attempt(check_paper_numbers.check, report)
    attempt(check_sharpness)
    attempt(check_formulas)
    with tempfile.TemporaryDirectory() as folder:
        attempt(check_many_links, folder)
    attempt(check_random_pairs, 400)
