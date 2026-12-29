# Paper A uses this for the HOMFLY-PT polynomials of the census knots (the counts of HOMFLY m-trivial knots). How to run it: see README.md of the paper folder.
"""For every recorded knot whose Jones polynomial is 1 modulo some number, test the stronger
property that its HOMFLY-PT polynomial is 1 modulo some number.

    sage -python /work/homfly_recorded.py RECORDS.csv [RECORDS.csv ...] > homfly.csv

The records are the files written by jones-scan. Only lines of kind "one" are read: these are
the knots with g of 2 or more, where g is the largest number dividing every coefficient of
(Jones polynomial - 1). If the HOMFLY-PT polynomial is 1 modulo m then so is the Jones
polynomial, so these lines contain every candidate.

Regina computes the HOMFLY-PT polynomial. For each knot the script prints
    name,knot_sig,g for Jones,g for HOMFLY-PT
where "g for HOMFLY-PT" is the largest number dividing every coefficient of
(HOMFLY-PT polynomial - 1). A summary by number of crossings goes to the error stream.
"""
import collections
import csv
import math
import re
import sys

sys.path.insert(0, "/work/pylib")
import regina

TERM = re.compile(r"([+-]?)\s*(\d*)\s*(?:x(?:\^(-?\d+))?)?\s*(?:y(?:\^(-?\d+))?)?$")


def coefficients(text):
    """Turn Regina's text for a polynomial in x and y, such as "x^-2 y^4 - 2 x^-4 + 5",
    into a dictionary {(power of x, power of y): coefficient}."""
    result = {}
    # Put a marker before each sign that separates two terms, then split there.
    for term in re.sub(r"\s([+-])\s", r"|\1", text.strip()).split("|"):
        match = TERM.match(term.strip())
        if match is None:
            raise ValueError(f"cannot read the term {term!r} in {text!r}")
        sign, number, x_power, y_power = match.groups()
        has_x, has_y = "x" in term, "y" in term
        value = int(number) if number else 1
        if sign == "-":
            value = -value
        key = (int(x_power) if x_power else (1 if has_x else 0),
               int(y_power) if y_power else (1 if has_y else 0))
        result[key] = result.get(key, 0) + value
    return result


def main():
    csv.field_size_limit(10 ** 7)
    counts = collections.Counter()
    for path in sys.argv[1:]:
        for record in csv.reader(open(path)):
            name, signature, kind, g_jones = record[0], record[1], record[2], int(record[3])
            if kind != "one":
                continue
            link = regina.Link.fromKnotSig(signature)
            poly = coefficients(str(link.homflyAZ()))
            # A check on the reading of Regina's text: setting x = 1 and y = 0 in the
            # HOMFLY-PT polynomial of any knot gives 1.
            if sum(value for (x, y), value in poly.items() if y == 0) != 1:
                raise ValueError(f"{name}: the polynomial read does not give 1 at x = 1, y = 0")
            poly[(0, 0)] = poly.get((0, 0), 0) - 1
            g_homfly = math.gcd(*poly.values()) if poly else 0
            crossings = link.size()
            counts[(crossings, g_jones, g_homfly)] += 1
            print(f"{name},{signature},{g_jones},{g_homfly}", flush=g_homfly != 1)
    for (crossings, g_jones, g_homfly), count in sorted(counts.items()):
        print(f"{crossings} crossings, g for Jones {g_jones}, g for HOMFLY-PT {g_homfly}: {count} knots", file=sys.stderr)


if __name__ == "__main__":
    main()
