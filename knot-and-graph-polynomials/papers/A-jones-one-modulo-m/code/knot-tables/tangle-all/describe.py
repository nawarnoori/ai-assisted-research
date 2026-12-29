# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Turn the raw lines of tangle-all (or reference.py) into explicit tangles, one line per
different tangle, and optionally check each with an independent Python bracket.

    python3 knot-tables/tangle-all/describe.py FAMILIES.txt SEEDS.csv HITS.csv [HITS2.csv ...] [--jones] [--all] > described.csv

SEEDS.csv has name,knot_sig lines for every knot named in the hits. For each hit line the
family word is filled in with n (for "every>N" lines n = N + 1 is used), its Conway
fraction is computed, and the lines are merged so that each (knot, crossing, p, fraction)
appears once. The original crossing itself (fraction 1) is left out. The tangle is then
written as a short word from its fraction (a regular continued fraction), whose crossing
count gives a bound on the crossing number of the new knot: crossings of the seed - 1 +
crossings of the tangle.

With --jones the new knot is built from that short word (tangles.replaced) and its Jones
polynomial is computed with the Python bracket of tangles.py, which shares no code with
the Rust program, and the script says whether V is 1, 1 modulo p, or t^j modulo p. Lines
marked exact (V exactly 1) are left out unless --all is given.

Output columns: name,crossing,p,fraction,word,crossings,lines,every,check
"""
import csv
import sys
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import tangles as T


def fraction_to_word(x):
    """A word for the tangle with fraction x (a Fraction or 'inf'), built from the regular
    continued fraction of |x|, so all slots have the same sign and the diagram is the
    alternating one with the fewest crossings for this tangle. Returns
    None for 0 and infinity (the two openings, which have no crossing)."""
    if x == "inf" or x == 0:
        return None
    if x < 0:
        # The mirror image: every slot changes sign and so does the fraction.
        return [(side, -a) for side, a in fraction_to_word(-x)]
    slots = []
    side = "h"
    while True:
        if side == "h":
            a = x.numerator // x.denominator
            if a != 0:
                slots.append(("h", a))
            rest = x - a
            if rest == 0:
                break               # started from F
            x = 1 / rest            # now the reciprocal; next slot is vertical
            side = "v"
        else:
            a = x.numerator // x.denominator
            slots.append(("v", a))
            rest = x - a
            if rest == 0:
                break               # started from E
            x = 1 / rest
            side = "h"
    word = list(reversed(slots))
    assert T.fraction(word) == original_fraction(word), "internal error"
    return word


def original_fraction(word):
    return T.fraction(word)


def read_families(path):
    words = {}
    for line in open(path):
        fields = line.strip().split(";")
        words[int(fields[0])] = fields[3]
    return words


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    with_jones = "--jones" in sys.argv
    keep_exact = "--all" in sys.argv
    families = read_families(args[0])
    csv.field_size_limit(10 ** 7)
    seeds = {r[0]: r[1] for r in csv.reader(open(args[1])) if len(r) >= 2}
    merged = {}
    for path in args[2:]:
        for row in csv.reader(open(path)):
            name, crossing, p, family, n_text = row[0], int(row[1]), int(row[2]), int(row[3]), row[4]
            if n_text == "TOO-WIDE":
                print("WARNING: a family was too wide to test:", ",".join(row), file=sys.stderr)
                continue
            exact = len(row) > 7 and row[7] == "exact"
            if exact and not keep_exact:
                continue
            every = n_text.startswith("every")
            n = int(n_text.split(">")[1]) + 1 if every else int(n_text)
            text = families[family].replace("*", str(n))
            word = [(s, k) for s, k in T.parse_word(text)]
            x = T.fraction(word)
            if x == 1:
                continue
            key = (name, crossing, p, str(x))
            entry = merged.setdefault(key, {"x": x, "lines": 0, "every": set(), "exact": exact})
            entry["lines"] += 1
            if every:
                entry["every"].add("%d:%s" % (family, families[family]))
    out = csv.writer(sys.stdout)
    out.writerow(["name", "crossing", "p", "fraction", "word", "crossings", "lines", "every", "check"])
    for (name, crossing, p, xs), entry in sorted(merged.items()):
        crossings, _ = T.decode(seeds[name])
        word = fraction_to_word(entry["x"])
        if word is None:
            total = len(crossings) - 1
            word_text = "opening " + ("F" if entry["x"] == 0 else "E")
        else:
            total = len(crossings) - 1 + sum(abs(k) for _, k in word)
            word_text = T.word_text(word)
        check = ""
        if with_jones and word is not None:
            knot = T.replaced(crossings, crossing, word)
            v = T.jones(knot)
            if v is None:
                check = "LINK"
            else:
                minus = {e: c for e, c in v.items()}
                minus[0] = minus.get(0, 0) - 1
                if not any(minus.values()):
                    check = "V=1"
                elif all(c % p == 0 for c in minus.values()):
                    check = "V=1 mod p"
                else:
                    reduced = {e: c % p for e, c in v.items() if c % p}
                    check = "V=t^%s mod p" % list(reduced)[0] if len(reduced) == 1 else "FAILS"
        out.writerow([name, crossing, p, xs, word_text, total, entry["lines"], " ".join(sorted(entry["every"])), check])


if __name__ == "__main__":
    main()
