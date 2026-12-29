"""The allowed polynomials modulo 3 that are not realised by the tables of knots (Section 6).

Run: python3 missing_polynomials.py > ../outputs/missing_polynomials.txt      (a few seconds)
The program was written separately from census/first_missing.py, which found the list first. It rests on two data files:
../data/realised_polynomials_width_10.txt (the different polynomials of width at most 10 in the tables, made by
census/small_width.rs) and ../data/named_words.txt (the knots found by our searches, and the knot POWER_18 with V = t^18).

A polynomial P is realised if V_K = P modulo 3 for a knot K. If P is realised, so are its mirror image P(1/t) and, by
connected sums with POWER_18 or its mirror image, t^18 P and t^-18 P. So the lowest power matters only modulo 18.
"""
import os
import sys
from named_links import read_words, read_missing, modulo_3
from temperley_lieb import analyse

HERE = os.path.dirname(os.path.abspath(__file__))
F = (1, -2, 3, -4, 4, -4, 3, -2, 1)
LARGEST = 10


def times(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def allowed_classes():
    """The classes modulo (3, f) of the integer polynomials in the four families of Aiello, Baader and Ferretti (Theorem 2).
    A member counts only if its value at e^(i pi/3) is +-(sqrt -3)^m, computed exactly in the ring of numbers a + b z
    with z^2 = z - 1."""
    h = times(times([-1, 0, 0, 1], [-1, 1]), [1, 0, 1])
    h2 = times(h, [-1, 2])
    values, root = set(), (1, 0)
    for _ in range(12):
        values |= {root, (-root[0], -root[1])}
        a, b = root                                   # multiply by sqrt(-3) = 2z - 1
        root = (-a - 2 * b, 2 * a + b)
    classes = set()
    for base, step in (([1], h), ([0, 1, 0, 1, -1], h2), ([0, 0, 1, 0, 1, -1, 1, -1], h), ([0, 2, -2, 3, -3, 2, -2, 1], h2)):
        for n in range(-1000, 1001):
            p = [(base[j] if j < len(base) else 0) + n * (step[j] if j < len(step) else 0) for j in range(8)]
            a, b, power = 0, 0, (1, 0)
            for c in p:
                a, b = a + c * power[0], b + c * power[1]
                power = (-power[1], power[0] + power[1])   # multiply by z
            if (a, b) in values:
                classes.add(tuple(c % 3 for c in p))
    return classes


def times_t(c):
    """t times a class modulo (3, f)."""
    return tuple(((c[j - 1] if j else 0) - c[7] * F[j]) % 3 for j in range(8))


def trim(low, c):
    first = next(j for j, x in enumerate(c) if x)
    last = max(j for j, x in enumerate(c) if x)
    return (low + first) % 18, tuple(c[first:last + 1])


def mirror(p):
    return (-(p[0] + len(p[1]) - 1)) % 18, p[1][::-1]


def allowed_in_windows():
    """For w = 7, ..., 10 and a = 0, ..., 17: the allowed polynomials with all powers in [a, a + w]."""
    classes = allowed_classes()
    shifted = {0: classes}
    for j in range(1, 37):
        shifted[j] = {times_t(c) for c in shifted[j - 1]}
    assert len(classes) == 10 and shifted[18] == classes
    table = {}
    for a in range(18):
        layer = {c + (0,) * (LARGEST - 7) for c in shifted[(18 - a) % 18]}   # t^-a times an allowed class
        for w in range(7, LARGEST + 1):
            if w > 7:
                layer = {tuple((x + m * (F[j - (w - 8)] if 0 <= j - (w - 8) < 9 else 0)) % 3 for j, x in enumerate(c))
                         for c in layer for m in range(3)}
            table[w, a] = {trim(a, c) for c in layer}
            assert len(table[w, a]) == 10 * 3 ** (w - 7)
    return table


def closed_under_sums(polynomials):
    """All products of width at most LARGEST, and mirror images, with the lowest power modulo 18."""
    found = set(polynomials) | {mirror(p) for p in polynomials}
    fresh = set(found)
    while fresh:
        new = set()
        for p in fresh:
            for q in found:
                if len(p[1]) + len(q[1]) - 2 <= LARGEST:
                    new.add(((p[0] + q[0]) % 18, tuple(x % 3 for x in times(p[1], q[1]))))
        fresh = new - found
        found |= fresh
    return found


def groups(polynomials):
    return {min(p, mirror(p)) for p in polynomials}


def digits(p):
    return "".join(map(str, p[1]))


def compute():
    tables = {}
    for line in open(os.path.join(HERE, "..", "data", "realised_polynomials_width_10.txt")):
        if not line.startswith("#"):
            low, d, name = line.split()
            tables[int(low) % 18, tuple(map(int, d))] = name
    words, own = read_words(), {}
    for name, (n, word) in words.items():
        if name.startswith(("KNOT_", "LATER_")):
            low, d = modulo_3(analyse(n, word, exact=False)["V"])
            own[low % 18, tuple(map(int, d))] = name
    allowed = allowed_in_windows()
    wanted = set().union(*allowed.values())
    listed = {n: (e[0] % 18, tuple(map(int, e[1]))) for n, e in read_missing().items()}
    result = dict(allowed=allowed, listed={n: min(p, mirror(p)) for n, p in listed.items()})
    result["tables_allowed"] = all(p in wanted for p in tables)
    primes = {p for p, name in tables.items() if ":" not in name}
    for label, start in (("primes", primes), ("tables", set(tables)), ("all", set(tables) | set(own))):
        found = closed_under_sums(start)
        result[label] = found
        result["missing_" + label] = groups(wanted - found)
    return result


if __name__ == "__main__":
    r = compute()
    number = {p: n for n, p in r["listed"].items()}
    print("every polynomial in the tables is allowed:", r["tables_allowed"])
    for label, text in (("primes", "prime knots with at most 19 crossings and connected sums"),
                        ("tables", "the same and the additional families"), ("all", "the same and the knots found by our searches")):
        print("\nrealised by " + text)
        for w in range(7, LARGEST + 1):
            counts = [len(r["allowed"][w, a] & r[label]) for a in range(18)]
            print("  width %d: %d of %d; for a = 0, ..., 17: %s" % (w, sum(counts), 18 * 10 * 3 ** (w - 7), " ".join(map(str, counts))))
        rest = r["missing_" + label]
        print("  not realised, up to t^18 and mirror image:", len(rest), " numbers:", sorted(number.get(p, 0) for p in rest))
    print("\nthe list in ../data/missing_polynomials.txt is exactly what the tables leave open:",
          r["missing_tables"] == set(r["listed"].values()))
