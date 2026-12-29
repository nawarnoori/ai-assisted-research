# Paper A uses this for the counts of Jones polynomials modulo 2 and 3 (the section on counting). How to run it: see README.md of the paper folder.
"""Write one alternating knot with 18 or 19 crossings for each Jones polynomial modulo 2
of width 18 or 19 found among them.

    python3 -I census/representatives_18a_19a.py > census/representatives_modulo_2_18a_19a.csv

Reads census/jones_18a.csv and census/jones_19a.csv, picks the first knot for each
polynomial modulo 2 of width 18 or 19, and then looks up the signatures of the picked
knots in download/18a-hyp.csv.bz2 and download/19a-hyp.csv.bz2. The output has the form
that census/check_representatives_with_regina.py reads: name, signature, lowest power,
coefficients modulo 2. Signatures are looked up in a second pass because holding all 49
million of them in memory would take many gigabytes.
"""
import bz2
import csv

picked = {}
seen = set()
for path in ["census/jones_18a.csv", "census/jones_19a.csv"]:
    for name, g, text in csv.reader(open(path)):
        low, coefficients = text.split("|")
        bits = [int(c) % 2 for c in coefficients.split()]
        first = bits.index(1)
        last = len(bits) - 1 - bits[::-1].index(1)
        if last - first not in (18, 19):
            continue
        key = (int(low) + first, "".join(map(str, bits[first:last + 1])))
        if key not in seen:
            seen.add(key)
            picked[name] = key
for path in ["download/18a-hyp.csv.bz2", "download/19a-hyp.csv.bz2"]:
    with bz2.open(path, "rt") as table:
        for line in table:
            name, signature = line.split(",")[:2]
            if name in picked:
                low, bits = picked[name]
                print(f"{name},{signature},{low},{bits}")
