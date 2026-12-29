# jones_modulo_p_windows.py and version-f/collect_modulo_3.py read the lists that this program writes. How to run the programs: see README.md of the paper folder.
"""Keep one knot for each Jones polynomial modulo 2 and modulo 3 from a stream of sig-jones lines.

    sig-jones < knots.csv | python3 -I census/reduce_polynomials.py OUTPUT

Reads lines `name,g,lowest power|coefficients` from the standard input. For the prime 2 it
keeps every different polynomial of width at most 20, for the prime 3 of width at most 12,
each with the first knot that has it, and writes them to OUTPUT at the end as lines
`prime,lowest power,coefficients without spaces,name`. It also writes every line whose g
(the largest number dividing all coefficients of V - 1) is at least 2 to OUTPUT.g. This
turns hundreds of millions of polynomials into the short lists that the counts in
jones_modulo_p_windows.py need.
"""
import sys

LARGEST = {2: 20, 3: 12}
kept = {2: {}, 3: {}}
with open(sys.argv[1] + ".g", "w") as special:
    count = 0
    for line in sys.stdin:
        name, g, text = line.rstrip("\n").split(",")
        count += 1
        if g != "1":
            special.write(line)
        low, coefficients = text.split("|")
        low = int(low)
        numbers = [int(c) for c in coefficients.split()]
        for prime in (2, 3):
            values = [c % prime for c in numbers]
            first = next(k for k, v in enumerate(values) if v)
            last = len(values) - 1 - next(k for k, v in enumerate(reversed(values)) if v)
            if last - first <= LARGEST[prime]:
                key = (low + first, "".join(map(str, values[first:last + 1])))
                if key not in kept[prime]:
                    kept[prime][key] = name
with open(sys.argv[1], "w") as out:
    for prime in (2, 3):
        for (low, digits), name in sorted(kept[prime].items()):
            out.write(f"{prime},{low},{digits},{name}\n")
print(f"{sys.argv[1]}: {count} knots, {len(kept[2])} polynomials modulo 2, {len(kept[3])} modulo 3", file=sys.stderr)
