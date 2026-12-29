"""The links named in the paper: components, d, k, level, symbol and Jones polynomial (Sections 4, 5 and 6).

All words are read from ../data/named_words.txt. For the knots of Table 3 (KNOT_n) and the three later knots
(LATER_n) the program also compares the polynomial modulo 3 with polynomial number n of
../data/missing_polynomials.txt, tests the condition of Aiello, Baader and Ferretti, and checks the classical values V(1) = 1,
V'(1) = 0, V(exp(2 pi i/3)) = 1 and V(i) = +-1.

Run: python3 named_links.py > ../outputs/named_links.txt      (about one minute)
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from temperley_lieb import analyse, poly_string
from allowed_modulo_3 import allowed

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")


def read_words():
    words = {}
    for line in open(os.path.join(DATA, "named_words.txt")):
        if not line.startswith("#"):
            p = line.split()
            words[p[0]] = (int(p[1]), [int(x) for x in p[2:]])
    return words


def read_missing():
    table = {}
    for line in open(os.path.join(DATA, "missing_polynomials.txt")):
        if not line.startswith("#"):
            p = line.split()
            table[int(p[0])] = (int(p[1]), p[2], int(p[4]))
    return table


def modulo_3(V):
    """Lowest power of t and the string of coefficients of the reduction modulo 3 of the polynomial of a knot."""
    P = {e // 2: c % 3 for e, c in V.items() if c % 3}
    low = min(P)
    return low, "".join(str(P.get(e, 0)) for e in range(low, max(P) + 1))


def classical_values_hold(V):
    """V(1) = 1, V'(1) = 0, V = 1 at the cube root of unity, V(i) = +-1, and the condition modulo 3."""
    P = {e // 2: c for e, c in V.items()}
    r3 = [sum(c for e, c in P.items() if e % 3 == j) for j in range(3)]
    real = sum(c * (1, 0, -1, 0)[e % 4] for e, c in P.items())
    imag = sum(c * (0, 1, 0, -1)[e % 4] for e, c in P.items())
    low = min(P)
    return (sum(P.values()) == 1 and sum(e * c for e, c in P.items()) == 0
            and r3[0] - r3[2] == 1 and r3[1] == r3[2] and imag == 0 and abs(real) == 1
            and bool(allowed(low, [P.get(e, 0) for e in range(low, max(P) + 1)])))


def matches(V, entry):
    """True when V modulo 3 is the listed polynomial up to a power of t^18."""
    low, coeffs = modulo_3(V)
    return coeffs == entry[1] and (low - entry[0]) % 18 == 0


if __name__ == "__main__":
    missing = read_missing()
    for name, (n, word) in read_words().items():
        r = analyse(n, word, exact=False)
        print(name, ": strands", n, " crossings", len(word), " components", r["comps"], " d", r["d"], " k", r["k"],
              " level", r["weight"], " symbol", r["symbol"], " |V(-1)|", abs(r["c"][0]))
        print("   c_j modulo 27, j = 0..6:", [a % 27 for a in r["c"][:7]])
        if name.startswith(("KNOT_", "LATER_")):
            number = int(name.split("_")[1])
            low, coeffs = modulo_3(r["V"])
            print("   V modulo 3: lowest power", low, "coefficients", coeffs, " equals polynomial", number, "up to t^18:",
                  matches(r["V"], missing[number]), " classical values and allowed:", classical_values_hold(r["V"]))
        print("   V =", poly_string(r["V"]))
