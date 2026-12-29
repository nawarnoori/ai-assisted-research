# Paper A uses this for a module that verify.py imports; it decodes knot signatures and replaces crossings by rows (Sections on twisting). How to run it: see README.md of the paper folder.
"""Twist one crossing of a knot and see how the Jones polynomial changes.

Run with plain Python 3 (no SageMath or Regina needed):
    python3 twist_family.py RECORDS.csv MINIMUM_G [MAXIMUM_TWISTS]

RECORDS.csv is a file written by jones-scan. For every knot in it of kind "one" whose
number g is at least MINIMUM_G, the script takes each crossing in turn and replaces it by a
row of n crossings twisted the same way, for odd n from -MAXIMUM_TWISTS to MAXIMUM_TWISTS
(n = 1 is the knot itself, n = -1 is the crossing switched). A row of crossings can run in
two directions, and both are tried. For each new knot it computes the Jones polynomial V
and the largest number g that divides every coefficient of V - 1, and prints the knots
whose g is 5 or more.

The point is to look for a whole family of knots, one for each n, in which g grows with n.

How it works. The Kauffman bracket of a diagram is A times the bracket of the diagram with
one crossing opened one way, plus 1/A times the bracket with it opened the other way. A row
of n crossings behaves the same, with two other weights that depend only on n. So two
bracket computations per crossing give the polynomial for every n.
"""

import csv
import math
import sys

NONE = None


# --- Polynomials in A and 1/A, kept as dictionaries from the power of A to the coefficient.

def add(p, q, factor=1):
    result = dict(p)
    for power, value in q.items():
        result[power] = result.get(power, 0) + factor * value
        if result[power] == 0:
            del result[power]
    return result


def multiply(p, q):
    result = {}
    for power_p, value_p in p.items():
        for power_q, value_q in q.items():
            power = power_p + power_q
            result[power] = result.get(power, 0) + value_p * value_q
    return {power: value for power, value in result.items() if value != 0}


def power_of(p, exponent):
    result = {0: 1}
    for _ in range(exponent):
        result = multiply(result, p)
    return result


LOOP = {2: -1, -2: -1}      # the value of a closed loop, -A^2 - A^-2


# --- Reading a knot signature (the same steps as decode() in jones-scan/src/bracket.rs).

def character_value(character):
    if "a" <= character <= "z":
        return ord(character) - ord("a")
    if "A" <= character <= "Z":
        return ord(character) - ord("A") + 26
    if "0" <= character <= "9":
        return ord(character) - ord("0") + 52
    return 62 if character == "+" else 63


def decode(signature):
    """Return (crossings, signs). Each crossing is its four arcs, anticlockwise, starting
    with the arc that arrives on the lower strand. Each sign is +1 or -1."""
    values = [character_value(c) for c in signature]
    n = values[0]
    steps = 2 * n
    bit_characters = (steps + 5) // 6
    crossing_at = values[1:1 + steps]

    def bit(array, step):
        return (values[1 + steps + array * bit_characters + step // 6] >> (step % 6)) & 1

    upper, lower = {}, {}
    for step in range(steps):
        (upper if bit(0, step) else lower)[crossing_at[step]] = step
    crossings, signs = [], []
    for crossing in range(n):
        u, l = upper[crossing], lower[crossing]
        arrive_l, leave_l = (l - 1) % steps, l
        arrive_u, leave_u = (u - 1) % steps, u
        if bit(1, u):
            signs.append(1)
            crossings.append((arrive_l, leave_u, leave_l, arrive_u))
        else:
            signs.append(-1)
            crossings.append((arrive_l, arrive_u, leave_l, leave_u))
    return crossings, signs


# --- The Kauffman bracket, one crossing at a time.

def join(joins, x, y):
    """Join the ends of arcs x and y in the dictionary `joins`. Returns 1 if a loop closes."""
    if x == y:
        return 1
    partner_x, partner_y = joins.get(x), joins.get(y)
    if partner_x is not None and partner_y is not None:
        del joins[x], joins[y]
        if partner_x == y:
            return 1
        joins[partner_x], joins[partner_y] = partner_y, partner_x
        return 0
    if partner_x is not None:
        del joins[x]
        joins[partner_x], joins[y] = y, partner_x
        return 0
    if partner_y is not None:
        del joins[y]
        joins[partner_y], joins[x] = x, partner_y
        return 0
    joins[x], joins[y] = y, x
    return 0


def bracket(crossings, opened=None):
    """The bracket of the diagram, with one closed loop left out so that a plain circle has
    bracket 1. `opened` may name one crossing and a way ("A" or "B") in which that crossing
    is opened with weight 1, instead of being summed over both ways."""
    states = {(): {0: 1}}
    for position, (a, b, c, d) in enumerate(crossings):
        last = position + 1 == len(crossings)
        ways = [(((a, d), (b, c)), 1, "A"), (((a, b), (c, d)), -1, "B")]
        if opened is not None and opened[0] == position:
            ways = [(pairs, 0, name) for pairs, _, name in ways if name == opened[1]]
        next_states = {}
        for key, poly in states.items():
            for pairs, shift, _ in ways:
                joins = dict(key)
                loops = join(joins, *pairs[0]) + join(joins, *pairs[1])
                if last:
                    loops -= 1
                term = multiply({shift: 1}, poly)
                term = multiply(term, power_of(LOOP, loops))
                new_key = tuple(sorted(joins.items()))
                next_states[new_key] = add(next_states.get(new_key, {}), term)
        states = next_states
    assert list(states) == [()]
    return states[()]


def jones_from_bracket(poly, writhe):
    """Turn a bracket into the Jones polynomial, as a dictionary from the power of t to the
    coefficient, or None if the result is not a polynomial in t = A^4. The sign convention
    is the one of jones-scan: multiply by (-A^3) to the power of the writhe."""
    sign = -1 if writhe % 2 else 1
    result = {}
    for power, value in poly.items():
        shifted = power + 3 * writhe
        if shifted % 4:
            return None
        result[shifted // 4] = sign * value
    return result


def divisor_of(jones):
    """The largest number dividing every coefficient of V - 1."""
    g = 0
    for power, value in jones.items():
        g = math.gcd(g, value - 1 if power == 0 else value)
    return g if 0 in jones else 1


def twisted(bracket_a, bracket_b, n, direction):
    """The bracket after replacing the crossing by a row of n crossings (n odd).

    A row can run in two directions. In direction 0, opening any crossing of the row the
    way that gave bracket_a leaves the rest of the row in place, and opening it the other
    way turns each remaining crossing into a small kink. Direction 1 is the same with the
    two ways exchanged. A negative n is a row of crossings of the opposite kind, for which
    the weights A and 1/A change places."""
    if direction == 1:
        bracket_a, bracket_b = bracket_b, bracket_a
    # The weight of the way that keeps the row is A^keep, of the other way A^(-keep).
    keep = 1 if (n > 0) == (direction == 0) else -1
    # A kink is one crossing of the collapsed row. Opening it the "keep" way gives a plain
    # strand; opening it the other way also splits off a closed loop. So it is worth
    # A^keep + A^-keep * (-A^2 - A^-2) = -A^(-3 * keep).
    kink = {-3 * keep: -1}
    count = abs(n)
    result = multiply({keep * count: 1}, bracket_a)
    # The row collapses at its first crossing that is opened the other way. If that
    # happens after `kept` crossings were kept, count - 1 - kept kinks are left.
    weight = {}
    for kept in range(count):
        term = multiply({keep * kept - keep: 1}, power_of(kink, count - 1 - kept))
        weight = add(weight, term)
    return add(result, multiply(weight, bracket_b))


def families(signature, maximum):
    """Yield (crossing, direction, n, jones) for every twisted knot."""
    crossings, signs = decode(signature)
    writhe = sum(signs)
    for index in range(len(crossings)):
        bracket_a = bracket(crossings, (index, "A"))
        bracket_b = bracket(crossings, (index, "B"))
        for direction in (0, 1):
            for n in range(-maximum, maximum + 1, 2):
                poly = twisted(bracket_a, bracket_b, n, direction)
                jones = jones_from_bracket(poly, writhe - signs[index] + n * signs[index])
                # Every knot has a Jones polynomial in whole powers of t with value 1 at
                # t = 1. Anything else means the formulas above are wrong.
                assert jones is not None and sum(jones.values()) == 1, (index, direction, n)
                yield index, direction, n, jones


def main():
    path, minimum = sys.argv[1], int(sys.argv[2])
    maximum = int(sys.argv[3]) if len(sys.argv) > 3 else 9
    csv.field_size_limit(10**7)
    for name, signature, kind, g, _, _ in csv.reader(open(path)):
        if kind != "one" or int(g) < minimum:
            continue
        rows = {}
        for index, direction, n, jones in families(signature, maximum):
            rows.setdefault((index, direction), []).append((n, divisor_of(jones)))
        for (index, direction), values in sorted(rows.items()):
            if any(value >= 5 for n, value in values if n != 1) or "--all" in sys.argv:
                listing = " ".join(f"{n}:{value}" for n, value in values)
                print(f"{name} g={g} crossing {index} direction {direction}: {listing}", flush=True)


if __name__ == "__main__":
    main()
