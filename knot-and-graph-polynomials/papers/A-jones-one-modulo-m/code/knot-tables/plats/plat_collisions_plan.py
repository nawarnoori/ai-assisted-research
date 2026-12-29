# Paper A uses this for test (e), plats. How to run it: see README.md of the paper folder.
"""Plan (slow reference) for the search for two different three-bridge tangles that
cannot be told apart modulo a prime.

    python3 plat_collisions_plan.py PRIME MAX_LENGTH

Setting. Take six points on a line and join them in pairs by three arcs below the line
without crossings ("cups"). There are five such pictures. A braid on six strands placed
on top of the cups (1,2), (3,4), (5,6) gives, through the Kauffman bracket rule
crossing = A * (no crossing) + A^-1 * (cap over cup), a combination of the five pictures
with coefficients that are polynomials in A. Call it the vector of the braid word. It is
everything the Jones polynomial can see of the tangle "braid on top of three cups": if the
tangle is closed by any other tangle, the bracket of the result is a fixed pairing with
this vector.

What is searched. Two words whose vectors agree modulo PRIME up to a factor c * A^e, but
do not agree over the integers up to a factor +-A^e. Such a pair w1, w2 gives knots at
once: the knot made from the word s2 s4 w2^-1 w1 closed by three caps and three cups
then has the bracket of an unknot drawing times c * A^e modulo PRIME, so its Jones
polynomial is a single power of t modulo PRIME (the power 0 means a knot for PRIME).

Method. Breadth first over words, keeping one word per vector (vectors that differ by a
factor +-A^e over the integers count as the same). For each new vector its form modulo
PRIME (up to c * A^e) is looked up among all earlier ones.

Output: one line per level with the number of new vectors, and a line "HIT w1 | w2" for
each pair found (letters 1..5 are the generators, negative numbers their inverses).
"""
import sys

POINTS = 6

def cup_diagrams():
    found = []
    def build(remaining, pairs):
        if not remaining:
            partner = [0] * POINTS
            for a, b in pairs:
                partner[a], partner[b] = b, a
            found.append(tuple(partner)); return
        first = remaining[0]
        for other in remaining[1:]:
            # Arcs below a line do not cross exactly when no arc has one end inside and one outside.
            if all((first < a < other) == (first < b < other) for a, b in pairs):
                build([x for x in remaining if x not in (first, other)], pairs + [(first, other)])
    build(list(range(POINTS)), [])
    return found

DIAGRAMS = cup_diagrams()
INDEX = {d: i for i, d in enumerate(DIAGRAMS)}
BASE = INDEX[(1, 0, 3, 2, 5, 4)]

def cap_on(d, i):
    """Put a cap over cup on points i, i+1 on top of diagram d. Returns (new diagram, loops)."""
    partner = list(DIAGRAMS[d])
    if partner[i] == i + 1:
        return d, 1
    a, b = partner[i], partner[i + 1]
    partner[a], partner[b] = b, a
    partner[i], partner[i + 1] = i + 1, i
    return INDEX[tuple(partner)], 0

CAP = [[cap_on(d, i) for d in range(len(DIAGRAMS))] for i in range(POINTS - 1)]

def add(target, exponent, value):
    v = target.get(exponent, 0) + value
    if v: target[exponent] = v
    else: target.pop(exponent, None)

def apply(vector, letter):
    """vector: list of 5 dictionaries {power of A: coefficient}. letter: +-(1..5)."""
    i, s = abs(letter) - 1, (1 if letter > 0 else -1)
    new = [dict() for _ in DIAGRAMS]
    for d, poly in enumerate(vector):
        target, loops = CAP[i][d]
        for e, c in poly.items():
            add(new[d], e + s, c)
            if loops:   # a closed loop has the value -A^2 - A^-2
                add(new[target], e - s + 2, -c); add(new[target], e - s - 2, -c)
            else:
                add(new[target], e - s, c)
    return new

def exact_form(vector):
    """The vector up to a factor +-A^e, as a tuple that can be compared."""
    low = min(min(p) for p in vector if p)
    items = sorted((e - low, d, c) for d, p in enumerate(vector) for e, c in p.items())
    sign = 1 if items[0][2] > 0 else -1
    return tuple((e, d, sign * c) for e, d, c in items)

def form_modulo(vector, prime):
    """The vector modulo the prime up to a factor c * A^e, or None if it is zero."""
    items = sorted((e, d, c % prime) for d, p in enumerate(vector) for e, c in p.items() if c % prime)
    if not items: return None
    low, inverse = items[0][0], pow(items[0][2], -1, prime)
    return tuple((e - low, d, c * inverse % prime) for e, d, c in items)

def vector_of(word):
    vector = [dict() for _ in DIAGRAMS]
    vector[BASE][0] = 1
    # The last letter of the word sits next to the cups, so it acts first.
    for letter in reversed(word):
        vector = apply(vector, letter)
    return vector

def main():
    prime, max_length = int(sys.argv[1]), int(sys.argv[2])
    start = vector_of([])
    seen_exact = {exact_form(start)}
    seen_modulo = {form_modulo(start, prime): ()}
    frontier = [((), start)]
    hits = 0
    for length in range(1, max_length + 1):
        new_frontier = []
        for word, vector in frontier:
            for letter in (1, -1, 2, -2, 3, -3, 4, -4, 5, -5):
                if word and word[0] == -letter: continue
                child = apply(vector, letter)
                key = exact_form(child)
                if key in seen_exact: continue
                seen_exact.add(key)
                new_word = (letter,) + word
                reduced = form_modulo(child, prime)
                if reduced in seen_modulo:
                    hits += 1
                    print("HIT", " ".join(map(str, new_word)), "|", " ".join(map(str, seen_modulo[reduced])), flush=True)
                else:
                    seen_modulo[reduced] = new_word
                new_frontier.append((new_word, child))
        frontier = new_frontier
        print("prime %d length %d: %d new vectors, %d in all, %d hits so far" % (prime, length, len(frontier), len(seen_exact), hits), flush=True)

if __name__ == "__main__":
    main()
