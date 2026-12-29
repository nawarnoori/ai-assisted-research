# Paper A uses this for the counts of Jones polynomials modulo 2 and 3 (the section on counting). How to run it: see README.md of the paper folder.
"""Write one knot for each Jones polynomial modulo 2 found among the prime knots.

    python3 -I census/representatives_modulo_2.py LARGEST_WIDTH > census/representatives_modulo_2.csv

Reads census/jones_upto16.csv and, if present, census/jones_17.csv (non-alternating knots
with 17 crossings) and census/jones_17a.csv (alternating ones) (name, g, polynomial)
and the signatures of the knots. For each polynomial modulo 2 of width at most
LARGEST_WIDTH it writes the first knot that has it: name, knot signature, lowest power,
and the coefficients modulo 2 as a string of 0 and 1. The file is the input of
census/check_representatives_with_regina.py, which recomputes these polynomials with
Regina, so that the count of polynomials does not rest on our own program alone.
"""
import csv
import glob
import os
import sys

LARGEST = int(sys.argv[1])
signature = {}
for path in ["twist/anchored/seeds_all_upto16.csv"] + sorted(glob.glob("../deploy-anchored/parts/b-*.csv")) + ["census/seeds_17a.csv"]:
    for line in open(path):
        name, sig = line.strip().split(",")[:2]
        signature[name] = sig
seen = set()
for path in ["census/jones_upto16.csv", "census/jones_17.csv", "census/jones_17a.csv"]:
    if not os.path.exists(path):
        continue
    for name, g, text in csv.reader(open(path)):
        low, coefficients = text.split("|")
        bits = [int(c) % 2 for c in coefficients.split()]
        first = bits.index(1)
        last = len(bits) - 1 - bits[::-1].index(1)
        key = (int(low) + first, "".join(map(str, bits[first:last + 1])))
        if last - first > LARGEST or key in seen:
            continue
        seen.add(key)
        print(f"{name},{signature[name]},{key[0]},{key[1]}")
