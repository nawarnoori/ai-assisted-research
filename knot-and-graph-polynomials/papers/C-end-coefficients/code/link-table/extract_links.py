"""Writes links.txt from the LinkInfo and KnotInfo tables in the Python package database_knotinfo, version of 16 December 2026.

Every line is: name | crossing number | number of components | alternating (Y or N) | planar diagram code, four numbers for each crossing.
The table LinkInfo contains one row for each choice of orientations; only the first row of each link is kept, because the paper uses
the crossing number, the number of components and the ends of V up to sign, which do not depend on the orientations.
One knot, 12n_814, is added; it is the example after Theorem B.

Usage: python3 extract_links.py FOLDER_WITH_THE_TWO_CSV_FILES > links.txt
"""
import csv
import re
import sys

csv.field_size_limit(10 ** 9)


def table(name):
    rows = csv.DictReader(open(f"{sys.argv[1]}/{name}_data_complete.csv"), delimiter="|")
    next(rows)                                                     # the second line of the file holds longer column names
    return rows


def line(name, row, components, code):
    print(name, row["crossing_number"], components, row["alternating"][:1], ",".join(re.findall(r"\d+", row[code])), sep="|")


seen = set()
for row in table("linkinfo"):
    name = row["name"].split("{")[0]
    if name not in seen:
        seen.add(name)
        line(name, row, row["components"], "pd_notation_vector")
for row in table("knotinfo"):
    if row["name"] == "12n_814":
        line("12n_814", row, 1, "pd_notation")
