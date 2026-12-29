"""Checks for Sections 10 to 17: Lemma 4.1(b), Theorem 1.8 in the form of formula (44), and the lemmas of its proof.

verify.py calls run(). The formula for lambda is computed here directly from (44), with the colours next to each crossing. The programs H1_*.py in the
folder programs, which were written while the proof was found, are run again for the lemmas. Needed: numpy. No proof depends on these checks.
"""
import os
import random
import re
import subprocess
import sys
from itertools import combinations, permutations

HERE = os.path.dirname(os.path.abspath(__file__))
PROGRAMS = os.path.join(HERE, "programs")
K = 6                                                     # power series in x are cut off at x^K


# ---------------------------------------------------------------- Lemma 4.1(b): products that contain Gamma_i
def add(p, q, shift, factor):
    for e, c in q.items():
        p[e + shift] = p.get(e + shift, 0) + factor * c


def times_loop(p, count):
    for _ in range(count):
        q = {}
        add(q, p, 1, -1)
        add(q, p, -1, -1)
        p = q
    return p


def state_sum(V, n, letters):
    """The state sum of the diagram D_Y, divided by one loop, as {power of s: coefficient}; S = 1 + s e, S^-1 = 1 + e/s, h = -s e."""
    ends = V.nested_ends(n)
    state = {ends: {0: 1}}
    for kind, i in letters:
        new = {}
        for match, value in state.items():
            turned, loop = V.turn_back(match, i)
            if kind != "h":
                add(new.setdefault(match, {}), value, 0, 1)
            add(new.setdefault(turned, {}), times_loop(value, 1) if loop else value, -1 if kind == "S-" else 1, -1 if kind == "h" else 1)
        state = new
    total = {}
    for match, value in state.items():
        seen, loops = set(), 0
        for a in range(2 * n):
            if a not in seen:
                loops += 1
                while a not in seen:
                    seen |= {a, match[a]}
                    a = ends[match[a]]
        add(total, times_loop(value, loops - 1), 0, 1)
    return {e: c for e, c in total.items() if c}


def trace(X, letters, n, size):
    """tr(Y) of Section 4.1 as a power series in x, by the operators on the exterior algebra (extra_checks.py)."""
    total = [0] * size
    for A in range(0, 1 << n, 2):
        v = {A: X.ser(size, 1)}
        for kind, i in reversed(letters):
            v = X.h_op(i, v, size) if kind == "h" else X.S_op(i, 1 if kind == "S+" else -1, v, size)
        c = v.get(A)
        if c:
            for _ in range(bin(A).count("1")):
                c = X.pmul(c, X.t_(size), size)
            total = [a + b for a, b in zip(total, c)]
    return total


def check_trace_with_h(V, X, number):
    ok, size = True, 8
    for _ in range(number):
        n = random.choice([2, 3, 4, 5])
        letters = [(random.choice(["S+", "S-", "h"]), random.randrange(n - 1)) for _ in range(random.randint(1, 9))]
        p = state_sum(V, n, letters)
        low = min(p)
        ok &= all((e - low) % 2 == 0 for e in p)
        c = V.expansion([p.get(low + 2 * k, 0) for k in range((max(p) - low) // 2 + 1)], size)
        value = trace(X, letters, n, size)
        good = False
        for shift in range(-40, 41):
            z = list(c)
            for _ in range(abs(shift)):
                z = X.pmul(z, X.t_(size) if shift > 0 else X.tinv(size), size)
            good |= z == value or [-a for a in z] == value
        ok &= good
    V.report("Lemma 4.1(b): tr(Y) = unit * V for products with Gamma_i, against the state sum, modulo x^%d" % size, ok, "%d products on 2 to 5 strands" % number)


# ---------------------------------------------------------------- formula (44)
def determinant(M):
    total = 0
    for p in permutations(range(len(M))):
        term = (-1) ** sum(p[a] > p[b] for a in range(len(M)) for b in range(a + 1, len(M)))
        for a, b in enumerate(p):
            term *= M[a][b]
        total += term
    return total


def nullspace(rows, n):
    """A basis of the solutions modulo 3 of the linear equations given by the rows."""
    rows, pivots, r = [[a % 3 for a in row] for row in rows], [], 0
    for c in range(n):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [a * rows[r][c] % 3 for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [(a - rows[i][c] * b) % 3 for a, b in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    basis = []
    for c in range(n):
        if c not in pivots:
            y = [0] * n
            y[c] = 1
            for i, q in enumerate(pivots):
                y[q] = -rows[i][c] % 3
            basis.append(y)
    return basis


def pass_letter(g, y):
    """The colours after the letter g (the action (12) of g), modulo 3."""
    y, i = list(y), abs(g) - 1
    a, b = y[i], y[i + 1]
    y[i], y[i + 1] = ((2 * a - b) % 3, a) if g > 0 else (b, (2 * b - a) % 3)
    return y


def colourings(word, n):
    """A basis of the 3-colourings of the closed braid with alternating sum 0 at the bottom (products act from right to left)."""
    columns = []
    for c in range(n):
        y = [int(a == c) for a in range(n)]
        for g in reversed(word):
            y = pass_letter(g, y)
        columns.append(y)
    rows = [[columns[c][r] - int(r == c) for c in range(n)] for r in range(n)]
    return nullspace(rows + [[(-1) ** a for a in range(n)]], n)


def explicit_lambda(word, basis, above):
    """Formula (44). The colours are read on one side of each crossing (above = False) or on the other side."""
    total, k = 0, [list(y) for y in basis]
    for g in reversed(word):
        after = [pass_letter(g, y) for y in k]
        here = after if above else k
        r = abs(g)
        rows = []
        for y in here[:2]:
            a = [0]
            for colour in y:
                a.append(colour - a[-1])
            rows.append((a[r - 1] - a[r], a[r] - a[r + 1]))
        (p, q), (u, v) = rows
        total += (1 if g > 0 else -1) * (p * v - q * u) * (here[2][r - 1] * here[3][r] - here[2][r] * here[3][r - 1])
        k = after
    return total % 3


def random_braid(n, conj, extra):
    word = []
    for _ in range(random.randint(0, 3)):
        s = random.randint(0, n - 5)
        word += conj([a + s for a in [1, 2, 3, 4] * 10], random.randint(0, 2 * n))
    for _ in range(random.randint(0, 4)):
        word += conj([random.choice([1, -1]) * random.randint(1, n - 1)] * 3, random.randint(0, n))
    for _ in range(extra):
        word += conj([random.choice([1, -1]) * random.randint(1, n - 1)], random.randint(0, 2 * n))
    return word


def check_formula(V, cases):
    from H1_check import calV
    ok_level = ok_alpha = ok_formula = ok_sides = ok_five = True
    seen = {0: 0, 2: 0}
    five = 0
    for n, number in cases:
        def conj(w, length):
            g = [random.choice([1, -1]) * random.randint(1, n - 1) for _ in range(length)]
            return g + w + [-a for a in reversed(g)]
        done = 0
        while done < number:
            word = random_braid(n, conj, n - 5)
            basis = colourings(word, n)
            if len(basis) != 4:
                continue
            done += 1
            c = calV(word, n)                                 # c_0, ..., c_5 modulo 3^8
            ok_level &= c[0] % 81 == 0 and c[1] % 27 == 0 and c[2] % 3 == 0 and c[3] % 3 == 0
            second, alpha = c[2] // 3 % 3, (c[4] - c[2] // 3) % 3
            ok_alpha &= alpha != 0 and (c[2] % 9 == 0) != (c[4] % 3 == 0)
            rho = second * alpha % 3
            value = explicit_lambda(word, basis, False)
            ok_sides &= value == explicit_lambda(word, basis, True)
            ok_formula &= (rho + value * value) % 3 == 0
            if rho in seen:
                seen[rho] += 1
        if n == 5:
            five = done
    V.report("Proposition 14.1: V in J_4, alpha is not 0; Theorem 1.8: exactly one of 9 | c_2 and 3 | c_4", ok_level and ok_alpha,
             "%d random closed braids with d = 4 on %s strands" % (sum(m for _, m in cases), ", ".join(str(n) for n, _ in cases)))
    V.report("Theorem 1.8: rho = -lambda^2 with lambda from formula (44)", ok_formula and seen[2] > 20, "rho = 0 for %d, rho = -1 for %d" % (seen[0], seen[2]))
    V.report("Formula (44): the colours can be read on either side of the crossings", ok_sides)
    chen = [-1, 2, 3, -4, 3] * 4
    values = []
    for word in (chen, [1, 2, 3, 4] * 10, [], chen + [1] * 3 + [-2] * 3):
        c = calV(word, 5)
        rho = (c[2] // 3) * (c[4] - c[2] // 3) % 3
        values.append((rho, explicit_lambda(word, colourings(word, 5), False) ** 2 % 3))
    V.report("rho = -1 for the Chen link, for C and after two 3-moves, rho = 0 for the trivial link; the same from formula (44)",
             values == [(2, 1), (2, 1), (0, 0), (2, 1)], str(values))


def check_programs(V):
    """The programs that were written while the proof was found, with smaller numbers of cases."""
    env = dict(os.environ, OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    for label, name, arguments in (
            ("Lemma 11.2 for single crossings, with the functions Z, and Q_c = Theta (Lemma 12.1), integers", "H1_local.py", []),
            ("Lemma 11.2, Lemma 15.1(b) and Lemma 16.1 modulo 9, 5 strands", "H1_run.py", ["5", "11", "120"]),
            ("Lemma 11.2, Lemma 15.1(b) and Lemma 16.1 modulo 9, 7 strands", "H1_run.py", ["7", "12", "40"]),
            ("Lemma 15.1(a) for d = 2, Lemma 15.2 and Lemma 16.2, 5 strands", "H1_general.py", ["5", "13", "150"]),
            ("Lemma 15.1(a) for d = 2, Lemma 15.2 and Lemma 16.2, 7 strands", "H1_general.py", ["7", "14", "50"]),
            ("Lemma 14.3 carried out, and the steps of Lemma 16.2", "H1_cut.py", ["5", "15", "25"])):
        run = subprocess.run([sys.executable, os.path.join(PROGRAMS, name)] + arguments, capture_output=True, text=True, env=env)
        lines = [l for l in run.stdout.strip().split("\n") if "failures" in l]
        ok = run.returncode == 0 and bool(lines) and all(re.search(r"failures (\{\}|0)( of \d+)?$", l) for l in lines)
        first = run.stdout.strip().split("\n")[0]
        V.report("%s (%s %s)" % (label, name, " ".join(arguments)), ok, first[:330] if ok else (run.stdout + run.stderr)[-300:])


def run(verify, extra):
    check_trace_with_h(verify, extra, 200)
    try:
        import numpy
    except ImportError:
        verify.report("Theorem 1.8 and the lemmas of its proof", None, "numpy not found")
        return
    sys.path.insert(0, PROGRAMS)
    check_formula(verify, ((5, 200), (7, 100), (9, 6)))
    check_programs(verify)
