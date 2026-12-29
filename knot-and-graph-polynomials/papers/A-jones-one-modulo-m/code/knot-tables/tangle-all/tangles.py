# Paper A uses this for test (b) and the table of knots for 5 outside the census. How to run it: see README.md of the paper folder.
"""Rational tangles put in place of one crossing of a knot: the shared Python code.

Plain Python 3, no packages. Imported by the other scripts in this folder; it has no
command of its own.

Conventions (the same as jones-scan/src/bracket_wide.rs). A crossing is written as its four
arcs (a, b, c, d), anticlockwise, starting at an end of the lower strand. The opening that
the bracket weights by A joins a to d and b to c; call that picture F. The other opening
joins a to b and c to d; call it E. Any tangle T that fills the small disc around the
crossing has a Kauffman bracket alpha * <F> + beta * <E> for two Laurent polynomials alpha,
beta in A, so the knot with T in place of the crossing has bracket

    alpha * P_F + beta * P_E,

where P_F and P_E are the brackets of the knot with the crossing opened as F and as E.

A rational tangle is built from F or E by twisting. A horizontal twist adds one crossing on
the side of the arcs d and c (a row in "direction 0" of build_twisted.py); a vertical twist
adds one on the side of b and c ("direction 1"). Their effect on the column (alpha, beta):

    horizontal  H = [[A, 0], [A^-1, -A^-3]]       vertical  V = [[-A^3, A], [0, A^-1]]

and the twists of the other handedness act by the inverse matrices. A tangle is written as
a word: a list of slots (side, n), innermost first, sides alternating, n a non-zero
integer. A word whose first slot is horizontal starts from F, one whose first slot is
vertical starts from E. The word [("h", 1)] is the original crossing itself.
"""

from fractions import Fraction

# --- Laurent polynomials in A as dictionaries {power: coefficient} -----------------------

def padd(p, q, factor=1):
    result = dict(p)
    for power, value in q.items():
        total = result.get(power, 0) + factor * value
        if total:
            result[power] = total
        else:
            result.pop(power, None)
    return result


def pmul(p, q):
    result = {}
    for e1, v1 in p.items():
        for e2, v2 in q.items():
            result[e1 + e2] = result.get(e1 + e2, 0) + v1 * v2
    return {e: v for e, v in result.items() if v}


def pmod(p, m):
    """The polynomial with every coefficient reduced to 0..m-1, zero terms removed."""
    return {e: v % m for e, v in p.items() if v % m}


def mono(power, value=1):
    return {power: value}


H = ((mono(1), {}), (mono(-1), mono(-3, -1)))
H_INV = ((mono(-1), {}), (mono(1), mono(3, -1)))
V = ((mono(3, -1), mono(1)), ({}, mono(-1)))
V_INV = ((mono(-3, -1), mono(-1)), ({}, mono(1)))
F = (mono(0), {})
E = ({}, mono(0))


def matvec(m, v):
    return (padd(pmul(m[0][0], v[0]), pmul(m[0][1], v[1])),
            padd(pmul(m[1][0], v[0]), pmul(m[1][1], v[1])))


def twist_matrix(side, n):
    """The matrix of one twist (n = +1 or -1) on the given side."""
    if side == "h":
        return H if n > 0 else H_INV
    return V if n > 0 else V_INV


def vector(word):
    """(alpha, beta) of the tangle written by `word`."""
    v = F if word[0][0] == "h" else E
    for side, n in word:
        m = twist_matrix(side, n)
        for _ in range(abs(n)):
            v = matvec(m, v)
    return v


def fraction(word):
    """Conway's fraction of the tangle, as a Fraction or the string 'inf'. F is 0, E is
    infinity, a horizontal twist adds 1, a vertical twist adds 1 to the reciprocal.
    Two words with the same fraction give the same tangle (Conway), which check_basics.py
    confirms on the brackets."""
    x = Fraction(0) if word[0][0] == "h" else None          # None stands for infinity
    for side, n in word:
        if n == 0:
            continue
        if side == "h":
            x = None if x is None else x + n
        else:
            if x is None:
                x = Fraction(1, n)
            elif x == 0:
                x = Fraction(0)
            else:
                inverse = 1 / x + n
                x = None if inverse == 0 else 1 / inverse
    return "inf" if x is None else x


def word_text(word):
    return " ".join("%s%d" % (side, n) for side, n in word)


def parse_word(text):
    return [(part[0], int(part[1:])) for part in text.split()]


# --- Building the diagram -----------------------------------------------------------------

def _row(start_pair, end_pair, side, n, new_arc):
    """Crossings of a row of |n| twists joining the arcs start_pair to end_pair.

    For side "h" the pair is (d-side arc, c-side arc), for side "v" it is (b-side arc,
    c-side arc). The crossings are written exactly as build_twisted.row writes them, so a
    first slot reproduces that function's rows."""
    count = abs(n)
    x = [start_pair[0]] + [new_arc() for _ in range(count - 1)] + [end_pair[0]]
    y = [start_pair[1]] + [new_arc() for _ in range(count - 1)] + [end_pair[1]]
    result = []
    for i in range(1, count + 1):
        if side == "h":          # x is e (side of a and d), y is f (side of b and c)
            result.append((x[i - 1], y[i - 1], y[i], x[i]) if n > 0 else (y[i - 1], y[i], x[i], x[i - 1]))
        else:                    # x is g (side of a and b), y is h (side of d and c)
            result.append((x[i - 1], x[i], y[i], y[i - 1]) if n > 0 else (x[i], y[i], y[i - 1], x[i - 1]))
    return result


def tangle_crossings(crossing, word, new_arc):
    """The crossings of the tangle `word` filling the disc of `crossing` = (a, b, c, d)."""
    a, b, c, d = crossing
    tangle = _first_row(crossing, word[0][0], word[0][1], new_arc)
    for side, n in word[1:]:
        if side == "h":
            old = (d, c)
        else:
            old = (b, c)
        fresh = (new_arc(), new_arc())
        rename = {old[0]: fresh[0], old[1]: fresh[1]}
        tangle = [tuple(rename.get(arc, arc) for arc in x) for x in tangle]
        tangle += _row(fresh, old, side, n, new_arc)
    return tangle


def _first_row(crossing, side, n, new_arc):
    a, b, c, d = crossing
    if side == "h":
        return _row((a, b), (d, c), "h", n, new_arc)
    return _row((a, d), (b, c), "v", n, new_arc)


def replaced(crossings, index, word):
    """The crossing list of the knot with crossing `index` replaced by the tangle `word`."""
    top = [max(max(x) for x in crossings) + 1]

    def new_arc():
        top[0] += 1
        return top[0] - 1

    result = []
    for i, x in enumerate(crossings):
        result.extend(tangle_crossings(x, word, new_arc) if i == index else [x])
    return result


def opened(crossings, index, way):
    """The crossing list with crossing `index` removed and its arcs joined as in F (a to d,
    b to c) or E (a to b, c to d): the knot or link of the tangle with fraction 0 or
    infinity."""
    a, b, c, d = crossings[index]
    rename = {d: a, c: b} if way == "F" else {b: a, d: c}
    result = []
    for i, x in enumerate(crossings):
        if i != index:
            result.append(tuple(rename.get(arc, arc) for arc in x))
    return result


# --- Bracket, writhe and Jones polynomial of a crossing list -------------------------------

def handling_order(crossings):
    """The order of bracket_wide.rs: always next the crossing with most arcs already open."""
    open_arcs, done, order = set(), set(), []
    for _ in crossings:
        best = max((i for i in range(len(crossings)) if i not in done),
                   key=lambda i: (sum(arc in open_arcs for arc in crossings[i]), -i))
        done.add(best)
        order.append(best)
        for arc in crossings[best]:
            open_arcs ^= {arc}
    return order


def _join(joins, x, y):
    if x == y:
        return 1
    px, py = joins.get(x), joins.get(y)
    if px is not None and py is not None:
        del joins[x], joins[y]
        if px == y:
            return 1
        joins[px], joins[py] = py, px
        return 0
    if px is not None:
        del joins[x]
        joins[px], joins[y] = y, px
        return 0
    if py is not None:
        del joins[y]
        joins[py], joins[x] = x, py
        return 0
    joins[x], joins[y] = y, x
    return 0


LOOP_POWERS = [{0: 1}, {2: -1, -2: -1}, {4: 1, 0: 2, -4: 1}]


def bracket(crossings, opened=None):
    """Kauffman bracket with a plain circle worth 1 (one loop left out at the end), the
    convention of bracket_wide.rs. `opened` = (index, "A" or "B") opens that crossing one
    way with weight 1. Returns a dictionary, or None if the diagram ends with no loop."""
    states = {(): {0: 1}}
    order = handling_order(crossings)
    for position, index in enumerate(order):
        a, b, c, d = crossings[index]
        last = position + 1 == len(order)
        ways = [((a, d), (b, c), 1, "A"), ((a, b), (c, d), -1, "B")]
        if opened is not None and opened[0] == index:
            ways = [(p, q, 0, name) for p, q, _, name in ways if name == opened[1]]
        nxt = {}
        for key, poly in states.items():
            for p, q, shift, _ in ways:
                joins = dict(key)
                loops = _join(joins, *p) + _join(joins, *q)
                if last:
                    if loops == 0:
                        return None
                    loops -= 1
                term = pmul(pmul(mono(shift), poly), LOOP_POWERS[loops])
                k = tuple(sorted(joins.items()))
                nxt[k] = padd(nxt.get(k, {}), term)
        states = nxt
    return states[()]


def components_and_writhe(crossings):
    """Walk along the strands, going straight on at every crossing. Returns the number of
    components and the writhe (right-handed minus left-handed crossings)."""
    places = {}
    for i, x in enumerate(crossings):
        for pos, arc in enumerate(x):
            places.setdefault(arc, []).append((i, pos))
    direction = {}            # (crossing, strand 0 or 1) -> position where the walk enters
    components = 0
    for start in range(len(crossings)):
        for strand in (0, 1):
            if (start, strand) in direction:
                continue
            components += 1
            i, pos = start, strand            # enter crossing `start` at position `strand`
            while (i, pos % 2) not in direction:
                direction[(i, pos % 2)] = pos
                out = (pos + 2) % 4
                arc = crossings[i][out]
                first, second = places[arc]
                i, pos = second if first == (i, out) else first
    writhe = 0
    for i in range(len(crossings)):
        lower_from_a = direction[(i, 0)] == 0     # lower strand runs a -> c
        upper_from_d = direction[(i, 1)] == 3     # upper strand runs d -> b
        writhe += 1 if lower_from_a == upper_from_d else -1
    return components, writhe


def jones(crossings):
    """Jones polynomial {power of t: coefficient} of a knot diagram, or None for a link.
    Same normalisation as bracket_wide.rs (multiply by (-A^3)^writhe, t = A^4)."""
    count, writhe = components_and_writhe(crossings)
    if count != 1:
        return None
    poly = bracket(crossings)
    sign = -1 if writhe % 2 else 1
    result = {}
    for power, value in poly.items():
        shifted = power + 3 * writhe
        assert shifted % 4 == 0
        result[shifted // 4] = sign * value
    return result


# --- Signatures ---------------------------------------------------------------------------

def _value(ch):
    if "a" <= ch <= "z":
        return ord(ch) - 97
    if "A" <= ch <= "Z":
        return ord(ch) - 65 + 26
    if "0" <= ch <= "9":
        return ord(ch) - 48 + 52
    return 62 if ch == "+" else 63


def decode(signature):
    """(crossings, signs) of a Regina knot signature, as decode() in bracket_wide.rs."""
    values = [_value(ch) for ch in signature]
    n = values[0]
    steps = 2 * n
    bits = (steps + 5) // 6
    at = values[1:1 + steps]

    def bit(array, step):
        return (values[1 + steps + array * bits + step // 6] >> (step % 6)) & 1

    upper, lower = {}, {}
    for step in range(steps):
        (upper if bit(0, step) else lower)[at[step]] = step
    crossings, signs = [], []
    for x in range(n):
        u, l = upper[x], lower[x]
        if bit(1, u):
            signs.append(1)
            crossings.append(((l - 1) % steps, u, l, (u - 1) % steps))
        else:
            signs.append(-1)
            crossings.append(((l - 1) % steps, (u - 1) % steps, l, u))
    return crossings, signs
