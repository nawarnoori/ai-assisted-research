# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Check the building blocks of tangles.py by direct computation.

    python3 knot-tables/tangle-all/check_basics.py SEEDS.csv [NUMBER_OF_TRIALS]

SEEDS.csv has lines name,knot_sig (small knots are best: the brute-force bracket is slow).
Checks, printing one line per kind of check and a final count of failures:
 1. each twist matrix times its inverse is the identity;
 2. writhe found by walking the diagram equals the sum of the crossing signs of the
    signature, and the Jones polynomial from tangles.jones has V(1) = 1;
 3. for random knots, crossings and words of up to 7 crossings: the bracket of the diagram
    built by tangles.replaced equals alpha * P_F + beta * P_E computed from the matrices;
 4. words with the same Conway fraction have brackets (alpha, beta) that agree up to a
    factor -A^3 to some power (so the fraction is a correct label for the tangle).
"""
import csv
import random
import sys
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import tangles as T


def random_word(rng, total):
    word, side = [], rng.choice("hv")
    while total > 0:
        n = rng.randint(1, total)
        total -= n
        word.append((side, n * rng.choice((1, -1))))
        side = "v" if side == "h" else "h"
    return word


def main():
    rng = random.Random(1)
    rows = [r for r in csv.reader(open(sys.argv[1])) if len(r) >= 2]
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    failures = 0

    for m, inv in ((T.H, T.H_INV), (T.V, T.V_INV)):
        for v in (T.F, T.E):
            if T.matvec(m, T.matvec(inv, v)) != v or T.matvec(inv, T.matvec(m, v)) != v:
                failures += 1
    print("1. matrices times inverses: done, failures so far", failures)

    bad = 0
    for name, sig in rows[:200]:
        crossings, signs = T.decode(sig)
        count, writhe = T.components_and_writhe(crossings)
        v = T.jones(crossings)
        if count != 1 or writhe != sum(signs) or sum(v.values()) != 1:
            bad += 1
    failures += bad
    print("2. writhe and V(1) = 1 on", min(200, len(rows)), "knots: failures", bad)

    bad = 0
    for trial in range(trials):
        name, sig = rng.choice(rows)
        crossings, _ = T.decode(sig)
        index = rng.randrange(len(crossings))
        word = random_word(rng, rng.randint(1, 7))
        pf = T.bracket(crossings, (index, "A"))
        pe = T.bracket(crossings, (index, "B"))
        alpha, beta = T.vector(word)
        predicted = T.padd(T.pmul(alpha, pf), T.pmul(beta, pe))
        built = T.replaced(crossings, index, word)
        direct = T.bracket(built)
        if direct is None:          # a diagram that is a link may still have a bracket
            direct = {}
        if predicted != direct:
            bad += 1
            print("   MISMATCH", name, index, T.word_text(word))
    failures += bad
    print("3. built diagram against alpha P_F + beta P_E:", trials, "trials, failures", bad)

    groups = {}
    for trial in range(3000):
        word = random_word(rng, rng.randint(1, 8))
        groups.setdefault(T.fraction(word), []).append(word)
    bad = 0
    compared = 0
    for key, words in groups.items():
        a0, b0 = T.vector(words[0])
        for w in words[1:]:
            a1, b1 = T.vector(w)
            compared += 1
            # find k with (a1, b1) = (-A^3)^k (a0, b0)
            ok = False
            for k in range(-20, 21):
                factor = {3 * k: (-1) ** (k % 2)}
                if T.pmul(factor, a0) == a1 and T.pmul(factor, b0) == b1:
                    ok = True
                    break
            if not ok:
                bad += 1
                if bad < 5:
                    print("   DIFFERENT", key, T.word_text(words[0]), "|", T.word_text(w))
    failures += bad
    print("4. same fraction, same bracket up to (-A^3)^k:", compared, "pairs in", len(groups), "fractions, failures", bad)
    print("total failures", failures)


if __name__ == "__main__":
    main()
