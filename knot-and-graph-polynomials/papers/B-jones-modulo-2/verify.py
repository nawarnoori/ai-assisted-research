"""Re-run every finite check on which paper.tex relies, and the tests of its formula.

Usage:   python3 -I verify.py [--regina FOLDER] [--write]
  --regina FOLDER   also compare with Regina, whose Python package is in FOLDER
  --write           first rewrite the generated parts of paper.tex (braid word and tables)
Every check prints PASS or FAIL.  The exit code is 0 only if every check passes.
Python 3 and its standard library are enough for everything except the comparison with Regina.
"""
import itertools
import os
import random
import re
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "code"))
from algebra import *                                          # noqa: E402,F403
import additions as extra                                      # noqa: E402
import diagrams                                                # noqa: E402
import state_sum                                               # noqa: E402

REGINA = None
if "--regina" in sys.argv:
    sys.path.insert(0, sys.argv[sys.argv.index("--regina") + 1])
    import regina as REGINA
failures = passes = 0
start_time = time.time()


def check(name, ok):
    """Count and print one check.  ok is a truth value or a function that computes it; an error
    inside the function counts as a failure, so that the other checks still run."""
    global failures, passes
    if callable(ok):
        try:
            ok = ok()
        except Exception as error:
            print("     %s: %s" % (type(error).__name__, error))
            ok = False
    passes, failures = passes + bool(ok), failures + (not ok)
    print("PASS" if ok else "FAIL", name, flush=True)


def T(*exponents):
    return frozenset(exponents)


# ------------------------------------------------------------ polynomials modulo 2 of knots
regina_count = 0
KNOWN = {}                                                     # integer polynomials computed so far


def jones_integer(n, S, mirror=False):
    """Compute V of K(n,S) over the integers from its diagram.  Return V, the number of
    crossings and the writhe.  The diagram, V(1) = 1 and V'(1) = 0 are checked."""
    global regina_count
    code, components, writhe, planar = diagrams.planar_code(*diagrams.diagram(n, S, mirror))
    assert components == 1 and planar, "not a planar diagram of a knot"
    v = state_sum.jones(code, writhe)
    assert all(type(c) is int for c in v.values()), "a coefficient is not an integer"
    assert sum(v.values()) == 1 and sum(e * c for e, c in v.items()) == 0, "V(1) or V'(1) is wrong"
    if REGINA:
        link = REGINA.Link.fromPD(code)
        assert link.countComponents() == 1 and link.isClassical() and link.writhe() == writhe
        j = link.jones()                                       # a polynomial in t^(1/2)
        w = {e: int(j[e].stringValue()) for e in range(j.minExp(), j.maxExp() + 1)}
        assert {e: c for e, c in w.items() if c} == {2 * e: c for e, c in v.items()}
        regina_count += 1
    KNOWN[n, tuple(S), mirror] = v
    return v, len(code), writhe


def jones_mod_2(n, S, mirror=False):
    v, crossings, writhe = jones_integer(n, S, mirror)
    return T(*(e for e, c in v.items() if c % 2)), crossings, writhe


def base(n):
    """The formula of Proposition 3.6 for V of the twist knot K_n modulo 2."""
    if n % 2:
        return add(shift(T(0, 1, 2), n + 1), T(1, 2))
    return add(shift(T(0, 1, 2), n - 2), T(-2, -1))


def m_n(n):
    return n - 3 if n % 2 else n - 6


def predicted(n, S, mirror=False):
    p = add(base(n), mul(shift(F, m_n(n)), T(*S)))
    return bar(p) if mirror else p


def solve(target):
    """The knot that the proof of the theorem gives for an allowed polynomial, else None."""
    for mirror in (False, True):
        p = bar(target) if mirror else target
        for n in range(6):
            g = divide(add(p, base(n)), F)
            if g is not None:
                return n, sorted(e - m_n(n) for e in g), mirror


REFERENCES = [("O", T(0)), ("3_1", T(1, 3, 4)), ("5_1", T(2, 4, 5, 6, 7)), ("5_2", T(1, 2, 4, 5, 6)),
              ("8_{21}", T(3, 4, 7)), ("9_{43}", T(0, 1, 7)), ("10_{140}", T(0, 1, 2, 3, 5, 6, 7)),
              ("10_{160}", T(0, 2, 3, 5, 6))]
EXAMPLES = [T(12), T(-12), T(2, 6, 8), T(-11, 3, 16), add(T(0), shift(F, -4)),
            add(T(0), shift(F, 20)), T(*range(-3, 4)), add(T(0, 1, 7), shift(F, -9))]


# ------------------------------------------------------------ generated parts of paper.tex
def tex_poly(p):
    def term(e):
        return "1" if e == 0 else "t" if e == 1 else "t^{%d}" % e
    return "+".join(term(e) for e in sorted(p))


def tex_set(S):
    return r"\{" + ",".join(map(str, S)) + r"\}" if S else r"\emptyset"


def table_rows(rows):
    out = []
    for name, p in rows:
        if solve(p) is None:                                   # the checks below then print FAIL
            out.append("NOT ALLOWED: " + tex_poly(p))
            continue
        n, S, mirror = solve(p)
        crossings = len(diagrams.diagram(n, S)[0])
        first = "$%s$ & " % name if name else ""
        out.append("%s$%s$ & $%d$ & $%s$ & %s & $%d$\\\\" % (
            first, tex_poly(p), n, tex_set(S), "yes" if mirror else "no", crossings))
    return "\n".join(out)


def tex_word():
    text = [(r"\sigma_%d" % g if g > 0 else r"\sigma_%d^{-1}" % -g) for g in U]
    lines = [r"\,".join(text[i:i + 13]) for i in range(0, len(text), 13)]
    return "\\begin{gather*}\n" + "\\\\\n".join(lines) + "\n\\end{gather*}"


GENERATED = {"braid": tex_word(), "references": table_rows(REFERENCES),
             "examples": table_rows([(None, p) for p in EXAMPLES])}
if "--write" in sys.argv and any("NOT ALLOWED" in body for body in GENERATED.values()):
    sys.exit("FAIL a polynomial of the tables is not allowed; paper.tex was not changed")
paper = os.path.join(HERE, "paper.tex")
if os.path.exists(paper):
    text = open(paper).read()
    for key, body in GENERATED.items():
        pattern = re.compile(r"(%%BEGIN GENERATED %s\n)(.*?)(%%END GENERATED %s\n)" % (key, key), re.S)
        found = pattern.search(text)
        if found and "--write" in sys.argv:
            text = text[:found.start(2)] + body + "\n" + text[found.end(2):]
    if "--write" in sys.argv:
        open(paper, "w").write(text)

# ------------------------------------------------------------ 1. the module M and the form
print("--- 1. The module M (Section 2 and Lemma 3.2)")
v, c1, c2, c3 = V0, *CUP
check("<v,v> = 0, <cup_1,v> = 0, <cup_2,v> = 1 + 1/t",
      form(v, v) == ZERO and form(c1, v) == ZERO and form(c2, v) == to_s(T(0, -1)))
det = add(mul(D, add(mul(D, D), ONE)), D)
check("the determinant of the form is d^3", det == power(D, 3) != ZERO)
check("the generators preserve the form", all(
    form(act([g], x), act([g], y)) == form(x, y) for g in (1, 2, 3, -1, -2, -3) for x in CUP for y in CUP))
check("the generators satisfy the braid relations on M", all(
    act([1, 2, 1], x) == act([2, 1, 2], x) and act([2, 3, 2], x) == act([3, 2, 3], x)
    and act([1, 3], x) == act([3, 1], x) and act([1, -1], x) == x for x in CUP))
check("sigma_1 v = v, sigma_1 cup_1 = t cup_1, sigma_1 cup_2 = cup_2 + s cup_1",
      act([1], v) == v and act([1], c1) == scale(T(2), c1) and act([1], c2) == vadd(c2, scale(S1, c1)))
burau = [T(0), T(-1), T(-2)]                                   # c_i = s^(1-i) cup_i
c = [scale(b, x) for b, x in zip(burau, CUP)]
check("in the basis cup_1, s^-1 cup_2, s^-2 cup_3 sigma_2 has the reduced Burau matrix",
      act([2], c[0]) == vadd(c[0], scale(T(2), c[1])) and act([2], c[1]) == scale(T(2), c[1])
      and act([2], c[2]) == vadd(c[2], c[1]))
J = [[D, T(-1), ZERO], [T(1), D, T(-1)], [ZERO, T(1), D]]
check("in this basis the form is the matrix J of Cooper and Long modulo 2",
      all(form(c[i], c[j]) == J[i][j] for i in range(3) for j in range(3)))

# ------------------------------------------------------------ 2. the braid u
print("--- 2. The braid u (Lemma 3.3)")
check("u has 52 letters after free reduction", len(U) == 52)
alpha, mu, lam = to_s(T(-1, 1, 2, 4)), T(-7, -3, -1, 3), T(-3, -1, 1, 3, 7, 11)
check("u v = v", act(U, v) == v)
check("u cup_1 = cup_1 + alpha v with the alpha of the paper", act(U, c1) == vadd(c1, scale(alpha, v)))
check("u cup_2 = cup_2 + mu cup_1 + lambda v with the mu and lambda of the paper",
      act(U, c2) == vadd(vadd(c2, scale(mu, c1)), scale(lam, v)))
chi_u = mul(shift(power(T(0, 1), 4), -4), T(0, 1, 2))
check("chi(u) = t^-4 (1+t)^4 (1+t+t^2)", chi(U) == to_s(chi_u) == mul(D, mu))
place, pairs = permutation_and_pairs(U)
check("u is pure and has exponent sum 0", place == [1, 2, 3, 4] and sum(pairs.values()) == 0)
print("     crossing sums of the pairs of strands of u:", pairs)
start = [{m: ONE} for m in MATCHINGS]
check("a, b and u act as the identity on the matchings of four points (algebra of diagrams)",
      all(tl_braid(w, x, 0) == x for w in (LETTER_A, LETTER_B, U) for x in start))

print("--- 3. Consequences, tested again by multiplying diagrams (Lemmas 3.1 to 3.5)")
ok = True
for k in range(-8, 9):
    w = reduce_word(conjugate(k))
    place, p = permutation_and_pairs(w)
    ok &= chi(w) == to_s(shift(chi_u, k)) and place == [1, 2, 3, 4]
    ok &= p[1, 2] + p[3, 4] == p[1, 3] + p[2, 4] == p[1, 4] + p[2, 3] == 0
check("chi(sigma_1^k u sigma_1^-k) = t^k chi(u) and the sums of pairs cancel, k = -8..8", ok)
ok = True
rnd = random.Random(1)
for _ in range(12):
    S = [rnd.randint(-5, 5) for _ in range(rnd.randint(1, 5))]
    x = to_s(mul(chi_u, add(*(T(k) for k in S))))
    X, Y = inserted_tangle(beta(S))
    ok &= X == add(ONE, x) and mul(D, Y) == x == chi(beta(S))
check("inserted tangle = 1 + chi (1 + E/d) for 12 random products of conjugates", ok)

# ------------------------------------------------------------ 4. the knots
print("--- 4. The knots without inserted braid and with one copy of u (Lemma 3.5 and Proposition 3.6)")
check("f = 1 + t^2 + t^6 + t^8, and f is the polynomial of Aiello, Baader and Ferretti modulo 2",
      F == T(0, 2, 6, 8) == T(*(i for i, x in enumerate([1, -2, 3, -4, 4, -4, 3, -2, 1]) if x % 2)))


def writhe_formula(n):
    return n + 2 if n % 2 else n - 2


def knots_without_and_with_u(n):
    V, _, writhe = jones_mod_2(n, [])
    W, _, writhe_u = jones_mod_2(n, [0])
    return (V == base(n) and writhe == writhe_u == writhe_formula(n)
            and add(V, W) == shift(F, m_n(n)))


for n in range(6):
    check("n = %d: writhe %d, V(K_n) and V(K(n,{0})) - V(K_n) = t^%d f" % (n, writhe_formula(n), m_n(n)),
          lambda: knots_without_and_with_u(n))
check("the same for n = 6,...,13", lambda: all(knots_without_and_with_u(n) for n in range(6, 14)))


def path_of_the_proof(n, S):
    """The path in the proof of Lemma 3.5, part by part.  Parts without crossings, cups and caps
    leave no trace in the drawing: the box for n = 0, and the second strand of Phi for empty S."""
    down, up = ["clasp down"] * 2, ["clasp up"] * 2
    parts = ["Phi", "cap of C"] + down + (["Phi"] if S else []) + ["arc 2", "into box top right"]
    if n % 2 == 0:
        parts += ["out of box bottom right", "cup of C"] + up + ["into box bottom left"]
    else:
        parts += ["out of box bottom left"] + down + ["cup of C", "into box bottom right"]
    parts += ["out of box top left", "arc 1"]
    return [x for x in parts if n or "box" not in x]


def path_is_right(n, S):
    parts, complete = diagrams.path(n, S)
    _, components, writhe, planar = diagrams.planar_code(*diagrams.diagram(n, S))
    return (parts == path_of_the_proof(n, S) and complete and components == 1 and planar
            and writhe == writhe_formula(n))


for n in range(-6, 7):
    check("n = %d: one component, passed in the order of the proof of Lemma 3.5, writhe %d" % (
        n, writhe_formula(n)), lambda: all(path_is_right(n, S) for S in ([], [0], [-2, 1, 3])))


def large_with_negative_writhe(n, S, mirror):
    v, crossings, writhe = jones_integer(n, S, mirror)
    print("     %d crossings, writhe %d, largest coefficient about 2^%d" % (
        crossings, writhe, max(map(abs, v.values())).bit_length()))
    return writhe < 0 and max(map(abs, v.values())) > 2 ** 53 and T(
        *(e for e, c in v.items() if c % 2)) == predicted(n, S, mirror)


check("exact integers for a large knot with odd negative writhe",
      lambda: large_with_negative_writhe(1, [-11, -10, -8, -3, -2, -1, 2, 5], True))
check("exact integers for a large knot with even negative writhe",
      lambda: large_with_negative_writhe(0, [-5, -3, 4, 5, 6, 14, 18], False))

print("--- 5. The eight classes and the count (Section 1 and proof of Theorem 1.1)")


def zmul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            r[a + b] = r.get(a + b, 0) + x * y
    return {a: x for a, x in r.items() if x}


def zadd(p, q, k=1):
    r = dict(p)
    for a, x in q.items():
        r[a] = r.get(a, 0) + k * x
    return {a: x for a, x in r.items() if x}


h = zmul(zmul({3: 1, 0: -1}, {1: 1, 0: -1}), {2: 1, 0: 1})
v31, v51, v821 = {4: -1, 3: 1, 1: 1}, {7: -1, 6: 1, 5: -1, 4: 1, 2: 1}, {7: 1, 6: -2, 5: 2, 4: -3, 3: 3, 2: -2, 1: 2}


def mod2(p):
    return T(*(e for e, c in p.items() if c % 2))


names = dict(REFERENCES)
check("f = (t^2 - t + 1) h over the integers, and h = 1+t+t^2+t^4+t^5+t^6 modulo 2",
      zmul({2: 1, 1: -1, 0: 1}, h) == dict(enumerate([1, -2, 3, -4, 4, -4, 3, -2, 1]))
      and mod2(h) == T(0, 1, 2, 4, 5, 6))
FAMILIES = [("O", "5_2", {0: 1}, {0: 1}), ("3_1", "10_{160}", v31, {1: 2, 0: -1}),
            ("5_1", "9_{43}", v51, {0: 1}), ("8_{21}", "10_{140}", v821, {1: 2, 0: -1})]
for even, odd, r, m in FAMILIES:
    check("family of %s modulo 2: %s for even n, %s for odd n (n = -8..8)" % (even, even, odd), all(
        mod2(zadd(r, zmul(h, m), n)) == names[odd if n % 2 else even] for n in range(-8, 9)))
check("the eight polynomials are different, with exponents in [0, 7]",
      len({p for _, p in REFERENCES}) == 8 and all(0 <= min(p) and max(p) <= 7 for _, p in REFERENCES))
check("the eight reference polynomials are pairwise not congruent modulo f", all(
    divide(add(p, q), F) is None for (_, p), (_, q) in itertools.combinations(REFERENCES, 2)))
for name, p in REFERENCES:
    if solve(p) is None:
        check("reference %s is allowed" % name, False)
        continue
    n, S, mirror = solve(p)
    check("reference %s = predicted V for n = %d, S = %s, mirror image %s" % (name, n, S, mirror),
          predicted(n, S, mirror) == p)
allowed = [T(*(e for e in range(8) if m >> e & 1)) for m in range(1, 256)]
check("exactly 8 polynomials of degree at most 7 are allowed", sorted(map(sorted, filter(solve, allowed)))
      == sorted(sorted(p) for _, p in REFERENCES))
for w in range(7, 14):
    count = sum(1 for m in range(1, 2 << w) if solve(T(*(e - 5 for e in range(w + 1) if m >> e & 1))))
    check("window [-5, %d]: %d allowed polynomials = 2^%d" % (w - 5, count, w - 4), count == 2 ** (w - 4))

print("--- 6. The formula against integer Jones polynomials, all exponents compared exactly")
tested = 0


def compare(knots):
    global tested
    good = 0
    for target, knot in knots:
        good += knot is not None and jones_mod_2(*knot)[0] == target
        tested += 1
    return good == len(knots)


check("the 8 reference polynomials", lambda: compare([(p, solve(p)) for _, p in REFERENCES]))
check("the examples of the second table (%d)" % len(EXAMPLES), lambda: all(map(solve, EXAMPLES))
      and compare([(p, solve(p)) for p in EXAMPLES]))
window = [T(*(e - 5 for e in range(11) if m >> e & 1)) for m in range(1, 1 << 11)]
window = [p for p in window if solve(p)]
check("all %d allowed polynomials with exponents in [-5, 5]" % len(window),
      lambda: len(window) == 64 and compare([(p, solve(p)) for p in window]))
rnd, knots, largest = random.Random(20261225), [], 0
for i in range(60):
    n, S, mirror = i % 6, sorted(rnd.sample(range(-9, 10), rnd.randint(1, 5))), rnd.random() < 0.5
    knots.append((predicted(n, S, mirror), (n, S, mirror)))
    largest = max(largest, len(diagrams.diagram(n, S)[0]))
check("60 random knots K(n,S) and mirror images, up to %d crossings" % largest, lambda: compare(knots))
print("     knots compared in this section:", tested)

# ------------------------------------------------------------ 7. odd primes
print("--- 7. Section 5: odd primes")
check("V(8_21) = 1 + (t-1)h and V(5_1) = V(3_1) - t h over the integers",
      zadd({0: 1}, zmul(h, {1: 1, 0: -1})) == v821 and zadd(v31, zmul(h, {1: -1})) == v51)
classes = set()
for n in range(3):
    for r, m in (({0: 1}, {0: n}), (v31, {1: 2 * n, 0: -n}), (v51, {0: n}), (v821, {1: 2 * n, 0: -n})):
        q = zadd(r, zmul(h, m))
        classes.add(tuple(q.get(e, 0) % 3 for e in range(8)))
check("the four families give 10 classes modulo 3", len(classes) == 10)
f3 = [1, -2, 3, -4, 4, -4, 3, -2, 1]


def residue3(p):
    p = list(p)
    for i in range(len(p) - 1, 7, -1):
        x = p[i]
        for j in range(9):
            p[i - 8 + j] = (p[i - 8 + j] - x * f3[j]) % 3
    return tuple(x % 3 for x in p[:8])


for c0 in (9, 10):
    total = half = 0
    for ends in itertools.product((1, 2), repeat=2):
        for inner in itertools.product(range(3), repeat=c0 - 1):
            if residue3((ends[0],) + inner + (ends[1],)) in classes:
                total += 1
                half += (ends[0] * ends[1] - (-1) ** c0) % 3 == 0
    check("span %d modulo 3, lowest exponent 0: %d allowed, %d with end product (-1)^c" % (c0, total, half),
          total == 40 * 3 ** (c0 - 9) and half == 20 * 3 ** (c0 - 9))
ok = True
for p in (17, 41, 73, 89, 97):
    i = next(x for x in range(p) if x * x % p == p - 1)
    c0 = next(x for x in range(p) if (x * x + i) % p == 0)
    w, wbar = {1: c0, 0: -c0 * i}, {-1: c0, 0: -c0 * i}
    ok &= all(x % p == 0 for x in zadd(zmul(w, wbar), {1: 1, -1: 1}).values())
check("w = c(t-i) satisfies w wbar = -(t+1/t) modulo 17, 41, 73, 89, 97", ok)

# ------------------------------------------------------------ 8. the statements added in version f
print("--- 8. Propositions 1.3 and 5.4, Corollary 3.7 and the remark in Section 5.1")
residues = [T(*(e for e in range(8) if m >> e & 1)) for m in range(256)]
check("of all 256 residues modulo f exactly the 8 allowed ones satisfy the four conditions of Proposition 1.3",
      {p for p in residues if extra.four_conditions(p)} == {p for _, p in REFERENCES})
spread = [T(*(e - 6 for e in range(13) if m >> e & 1)) for m in range(1 << 13)]
check("the four conditions agree with 'allowed' for all 8192 polynomials with exponents in [-6, 6]",
      all(extra.four_conditions(p) == bool(p and solve(p)) for p in spread))
check("1 + t + t^3 is 1 + (t-1)^2 + (t-1)^3 modulo 2",
      T(0, 1, 3) == add(T(0), power(T(0, 1), 2), power(T(0, 1), 3)))


def jones_of_braid(word, strands):
    """The Jones polynomial of a closed braid and the determinant of the knot, or None for a link."""
    code, components, writhe, planar = diagrams.planar_code(*extra.closed_braid(word, strands))
    if components != 1:
        return None
    assert planar
    return state_sum.jones(code, writhe), extra.determinant(code)


def arf_sample(size):
    """D_2 = D_3 = Arf modulo 2.  Arf is read off the determinant modulo 8 (Levine's criterion)."""
    rnd, good, arfs, different = random.Random(27), 0, [0, 0], set()
    while sum(arfs) < size:
        n = rnd.randint(2, 5)
        word = [rnd.choice((1, -1)) * rnd.randint(1, n - 1) for _ in range(rnd.randint(n - 1, 16))]
        if {abs(g) for g in word} != set(range(1, n)):
            continue
        found = jones_of_braid(word, n)
        if found:
            v, det_k = found
            arf = 0 if det_k % 8 in (1, 7) else 1
            arfs[arf] += 1
            different.add(tuple(sorted(v.items())))
            good += extra.d(v, 2) % 2 == extra.d(v, 3) % 2 == arf and extra.five_conditions(v)
    print("     Arf 0: %d knots, Arf 1: %d knots, %d different polynomials" % (*arfs, len(different)))
    return good == size and min(arfs) > size // 10


check("D_2(V) = D_3(V) = Arf modulo 2 and conditions (1)-(5) for 400 closed braids", lambda: arf_sample(400))
v52 = {1: 1, 2: -1, 3: 2, 4: -1, 5: 1, 6: -1}
check("the Jones polynomials of 3_1, 5_1 and 5_2 over the integers, from diagrams",
      lambda: jones_of_braid([1] * 3, 2)[0] == v31 and jones_of_braid([1] * 5, 2)[0] == v51
      and KNOWN[3, (), False] == v52)
check("their values at i are -1, -1, 1, and at the sixth root of unity z they are 2z-1, -1, -1",
      [extra.at_i(v) for v in (v31, v51, v52)] == [(-1, 0), (-1, 0), (1, 0)]
      and [extra.at_zeta(v) for v in (v31, v51, v52)] == [(-1, 2), (-1, 0), (-1, 0)])


def members(p):
    """The residues modulo (p, f) of the members of the four families that satisfy (1)-(5)."""
    found = set()
    for k in range(p):
        for sign in (1, -1):
            for _, _, r, factor in FAMILIES:
                one = -1 if r is v51 else 1                    # -1+2n = +-3^k, else 1+2n = +-3^k
                q = zadd(r, zmul(h, factor), (sign * 3 ** k - one) // 2)
                assert extra.five_conditions(q)
                found.add(extra.residue(q, p))
    return found


def count_classes(p):
    knots = extra.generated_classes([extra.residue(v, p) for v in (v31, v51, v52)], p)
    expected = {2: 8, 3: 10}.get(p) or 4 * extra.subgroup_order(p)
    return knots == members(p) and len(knots) == expected


primes = [p for p in range(2, 50) if all(p % k for k in range(2, p))]
check("classes modulo (p, f) of the sums of 3_1, 5_1, 5_2 = classes of the families; 8, 10 and 4m of them, p < 50",
      lambda: all(count_classes(p) for p in primes))
print("     4m for p = 5, 7, 11, 13, 17:", [4 * extra.subgroup_order(p) for p in (5, 7, 11, 13, 17)])


def infinite_families():
    """The first six knots of the family of Corollary 3.7 for each of the eight reference polynomials."""
    j0 = KNOWN[0, (6, 8, 10), False]
    j = zmul(j0, {-e: c for e, c in j0.items()})
    if mod2(j0) != T(12) or mod2(j) != T(0) or j == {0: 1}:
        return False
    found = set()
    for _, p in REFERENCES:
        n, S, mirror = solve(p)
        v = KNOWN[n, tuple(S), mirror]
        for _ in range(6):
            if mod2(v) != p:
                return False
            found.add(tuple(sorted(v.items())))
            v = zmul(v, j)
    return len(found) == 48


check("Corollary 3.7: 6 knots for each reference polynomial, 48 different Jones polynomials over the integers",
      infinite_families)


def lifts():
    rnd, fz = random.Random(3), dict(enumerate(extra.FZ))
    for _ in range(300):
        even, odd, r, factor = rnd.choice(FAMILIES)
        n, g = rnd.randint(0, 1), T(*rnd.sample(range(-9, 10), rnd.randint(0, 6)))
        lift = zadd(zadd(r, zmul(h, factor), n), zmul(fz, {e: 1 for e in g}))
        if not extra.five_conditions(lift) or mod2(lift) != add(names[odd if n else even], mul(F, g)):
            return False
    return True


check("300 allowed polynomials lift to R + fG with the conditions (1)-(5)", lifts)
check("the determinant of the form over the integers is delta (t + 1/t), delta = -(s + 1/s)",
      zadd(zmul({1: -1, -1: -1}, zmul({1: -1, -1: -1}, {1: -1, -1: -1})), {1: -1, -1: -1}, -2)
      == zmul({1: -1, -1: -1}, {2: 1, -2: 1}))
image = act(U, c[1])
column = [mul(bar(b), x) for b, x in zip(burau, image)]        # the column of c_2 in the basis c_1, c_2, c_3
check("the entries of the matrix of u are polynomials in t, and chi(u) = (1+t) m_12 + m_22 + 1",
      all(e % 2 == 0 for x in column for e in x) and add(mul(T(0, 2), column[0]), column[1], ONE) == chi(U))


def square_field(p):
    """w = c(t-i) with c^2 = -i in the field with p^2 elements satisfies w wbar = -(t + 1/t)."""
    r = next(x for x in range(p) if pow(x, (p - 1) // 2, p) == p - 1)

    def times(x, y):
        return (x[0] * y[0] + r * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p
    field = [(x, y) for x in range(p) for y in range(p)]
    minus = (p - 1, 0)
    i = next(x for x in field if times(x, x) == minus)
    root = next(x for x in field if times(x, x) == times(minus, i))
    square, mixed = times(root, root), times(times(root, root), times(minus, i))
    constant = tuple((x + y) % p for x, y in zip(square, times(square, times(i, i))))
    return constant == (0, 0) and mixed == minus


check("isotropic vectors exist over the field with p^2 elements, p = 3, 5, 7, 11, 13",
      lambda: all(square_field(p) for p in (3, 5, 7, 11, 13)))


def free_group():
    x, s1, s2 = extra, extra.S1, extra.S2
    ok = all(x.apply(s, x.apply(r, [g])) == [g] == x.apply(r, x.apply(s, [g])) for g in (1, 2)
             for s, r in ((s1, x.S1_INVERSE), (s2, x.S2_INVERSE)))
    ok &= all(x.apply(s1, x.apply(s2, x.apply(s1, [g]))) == x.apply(s2, x.apply(s1, x.apply(s2, [g]))) for g in (1, 2))
    a, b = LETTER_A, LETTER_B
    for left, right in (([1] + a + [-1], a), ([2] + a + [-2], b), ([1] + b + [-1], b + inverse(a)),
                        ([2] + b + [-2], b + inverse(a) + b), ([3], inverse(a) + [1])):
        ok &= x.artin(left) == x.artin(right)
    return ok and x.artin(a) != x.artin(b)


check("S_1, S_2 are automorphisms with S_1 S_2 S_1 = S_2 S_1 S_2, and sigma_1, sigma_2 act on a, b in the same way",
      free_group)


def two_commutators():
    u = [(1 if name == "a" else 2) * (1 if n > 0 else -1) for name, n in U_SYLLABLES for _ in range(abs(n))]
    u1, w1 = extra.apply(extra.S1, u), [1] + U + [-1]
    k, w = extra.commutator(u, u1), extra.commutator(U, w1)
    words = extra.commutator(k, u), extra.commutator(k, u1)
    braids = extra.commutator(w, U), extra.commutator(w, w1)
    print("     letters of the two braids: %d, %d; reduced words in a, b: %d, %d" % (
        *map(len, braids), *map(len, words)))
    return all(words) and [len(x) for x in braids] == [518, 416] and all(
        act(x, y) == y for x in braids for y in CUP)


check("[c,u] and [c,u'] act as the identity on M modulo 2 and are non-trivial in the free group on a, b", two_commutators)

# ------------------------------------------------------------ 9. the text of the paper
print("--- 9. The generated parts of paper.tex")
text = open(paper).read() if os.path.exists(paper) else ""
for key, body in GENERATED.items():
    check("paper.tex contains the current '%s'" % key,
          "%%BEGIN GENERATED %s\n%s\n%%END GENERATED %s\n" % (key, body, key) in text)
if REGINA:
    print("Regina", REGINA.versionString(), "agreed over the integers on", regina_count, "diagrams, writhes included")
else:
    print("Regina was not used in this run")
print("checks passed: %d, failed: %d, %.0f seconds" % (passes, failures, time.time() - start_time))
sys.exit(1 if failures else 0)
