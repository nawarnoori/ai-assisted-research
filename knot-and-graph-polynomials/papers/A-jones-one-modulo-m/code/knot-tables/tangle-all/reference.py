# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Reference version of the all-rational-tangles test, in plain exact arithmetic.

    python3 knot-tables/tangle-all/reference.py FAMILIES.txt PRIMES [--exact] < knots.csv > hits.csv

FAMILIES.txt is written by families.py; PRIMES is a list such as 5,7; knots.csv has lines
name,knot_sig. For every crossing of every knot, every family B(n) = r . W . M^n . u of
the file and every prime p, it finds every integer n for which the bracket of the knot
with the tangle in place of the crossing is a single term c A^k modulo p. (For p >= 5
that is the same as V = t^j modulo p for the resulting knot, and a link can never pass.)

Why a finite range of n is enough. Write lambda, mu for the two eigenvalues of M (A and
-A^-3 for H, -A^3 and A^-1 for V). Then (1 + A^4) B(n) = lambda^n X + mu^n Y with X, Y
fixed polynomials, and the two shifted copies move apart by 4 powers of A per step of n.
Once they are more than 4 powers apart (|n| > N), a single term times (1 + A^4) can only
come from one copy being 0 and the other being c A^j (1 + A^4); then every n beyond N
works, and n = N + 1 shows it. N is computed from the degree ranges of r, W and u alone
(the same formula as the Rust program), so both programs test the same n.

Output lines (the same as the Rust program tangle-all writes):
    name,crossing,p,family,n,c,k,exact
n is a number, or "every>N" when all |n| > N work; c and k say the bracket is c A^k modulo
p; exact is "exact" when the bracket is exactly +-A^k (so V = 1 exactly). Lines marked
exact are written only with --exact (otherwise only counted on standard error).
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import tangles as T

SLOPES = {"h": (1, -3), "v": (3, -1)}


def parse_poly(text):
    if text == "0":
        return {}
    low, coefficients = text.split(":")
    return {int(low) + i: int(c) for i, c in enumerate(coefficients.split(",")) if int(c)}


def read_families(path):
    families = []
    for line in open(path):
        index, kind, side, word, u, w = line.strip().split(";")
        u = tuple(parse_poly(x) for x in u.split("|"))
        w = [parse_poly(x) for x in w.split("|")]
        families.append((int(index), kind, side, word, u, ((w[0], w[1]), (w[2], w[3]))))
    return families


def degree_range(p):
    return (min(p), max(p)) if p else None


def union(*ranges):
    ranges = [r for r in ranges if r is not None]
    if not ranges:
        return None
    return (min(r[0] for r in ranges), max(r[1] for r in ranges))


def shift(r, s):
    return None if r is None else (r[0] + s, r[1] + s)


def dot_range(row_ranges, col_ranges):
    """Range containing the support of sum_j row_j * col_j, from the factors' ranges."""
    parts = []
    for a, b in zip(row_ranges, col_ranges):
        if a is not None and b is not None:
            parts.append((a[0] + b[0], a[1] + b[1]))
    return union(*parts)


def bound(rho_ranges, u_ranges, mu_ranges, side):
    """The N of the module docstring, or None when B(n) is 0 for every n."""
    b0 = dot_range(rho_ranges, u_ranges)
    b1 = dot_range(rho_ranges, mu_ranges)
    if b0 is None and b1 is None:
        return None
    lam, mu = SLOPES[side]
    whole = union(b1, shift(b0, min(lam, mu)), shift(b0, max(lam, mu)))
    width = whole[1] - whole[0]
    return (width + 4) // 4 + 1


def row_times_matrix(r, w, m=None):
    out = []
    for j in range(2):
        value = T.padd(T.pmul(r[0], w[0][j]), T.pmul(r[1], w[1][j]))
        out.append(T.pmod(value, m) if m else value)
    return tuple(out)


def dot(r, v, m=None):
    value = T.padd(T.pmul(r[0], v[0]), T.pmul(r[1], v[1]))
    return T.pmod(value, m) if m else value


def vectors(side, u, n, m=None):
    """M^n u for the free side, exactly (reduced modulo m if given)."""
    matrix = T.twist_matrix(side, 1 if n >= 0 else -1)
    v = u
    for _ in range(abs(n)):
        v = T.matvec(matrix, v)
        if m:
            v = (T.pmod(v[0], m), T.pmod(v[1], m))
    return v


def single_term(p):
    return len(p) == 1


def main():
    families = read_families(sys.argv[1])
    primes = [int(x) for x in sys.argv[2].split(",")]
    write_exact = "--exact" in sys.argv
    counts = {"knots": 0, "crossings": 0, "lines": 0, "exact": 0}
    for line in sys.stdin:
        parts = line.strip().split(",")
        if len(parts) < 2:
            continue
        name, signature = parts[0], parts[1]
        crossings, _ = T.decode(signature)
        counts["knots"] += 1
        for index in range(len(crossings)):
            counts["crossings"] += 1
            r_exact = (T.bracket(crossings, (index, "A")), T.bracket(crossings, (index, "B")))
            for p in primes:
                r = (T.pmod(r_exact[0], p), T.pmod(r_exact[1], p))
                for fam_index, kind, side, word, u, w in families:
                    rho = row_times_matrix(r, w, p)
                    u_p = (T.pmod(u[0], p), T.pmod(u[1], p))
                    mu = vectors(side, u_p, 1, p)
                    n_bound = bound([degree_range(x) for x in rho], [degree_range(x) for x in u_p],
                                    [degree_range(x) for x in mu], side)
                    if n_bound is None:
                        continue
                    for n in list(range(-n_bound, n_bound + 2)):
                        value = dot(rho, vectors(side, u_p, n, p), p)
                        # For a knot the single term must be +-A^k (V(1) = 1); +-2 A^k and the
                        # like can only come from links, which are not wanted.
                        if not single_term(value) or list(value.values())[0] not in (1, p - 1):
                            continue
                        (k, c), = value.items()
                        exact_value = dot(row_times_matrix(r_exact, w), vectors(side, u, n))
                        exact = len(exact_value) == 1 and abs(list(exact_value.values())[0]) == 1
                        n_text = "every>%d" % n_bound if n == n_bound + 1 else str(n)
                        if exact:
                            counts["exact"] += 1
                            if not write_exact:
                                continue
                        print("%s,%d,%d,%d,%s,%d,%d,%s" % (name, index, p, fam_index, n_text, c, k, "exact" if exact else ""))
                        counts["lines"] += 1
    print("%(knots)d knots, %(crossings)d crossings, %(lines)d lines written, %(exact)d exact cases" % counts, file=sys.stderr)


if __name__ == "__main__":
    main()
