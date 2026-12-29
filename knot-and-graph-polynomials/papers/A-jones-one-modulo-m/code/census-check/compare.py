"""Compares the results of run.sh with Tables 1 and 2 of paper.tex.

Usage: python3 compare.py WORK_FOLDER paper.tex. Called by run.sh. It ends with an error if a number differs.
"""
import collections
import re
import sys
from pathlib import Path

work, paper = Path(sys.argv[1]), Path(sys.argv[2]).read_text()
counts, powers, five, read, unreadable = collections.defaultdict(collections.Counter), collections.Counter(), [], 0, 0
trivial = 0
files = sorted(work.glob("*.txt"))
assert len(files) == 11, "eleven result files are expected"
for file in files:
    lines = file.read_text().splitlines()
    total = re.fullmatch(r"TOTAL read=(\d+) unreadable=(\d+) hits=\d+", lines[-1])
    read, unreadable = read + int(total[1]), unreadable + int(total[2])
    for line in lines[:-1]:
        crossings, name = int(re.match(r"\d+", line)[0]), line.split()[0]
        if found := re.search(r" g=(\d+) ", line):
            g = int(found[1])
            trivial += g == 0
            counts[crossings][min(g, 6)] += 1
            if g == 5:
                five.append(name)
        elif found := re.search(r" mono p=(\d+) k=(-?\d+) ", line):
            powers[int(found[1]), abs(int(found[2])), crossings] += 1


def block(name):
    return re.search(r"% ?BEGIN GENERATED " + name + r"\n(.*?)% ?END GENERATED", paper, re.S).group(1)


printed = {}
for row in block("counts").splitlines():
    n, *numbers = [int(re.sub(r"[^\d]", "", x)) for x in row.split("&")]
    printed[n] = numbers
printed_five = sorted(x.replace("\\_", "_") for x in re.findall(r"texttt\{(.*?)\}", block("four knots")))
computed = {n: [counts[n][g] for g in range(2, 7)] for n in printed}
good = {
    f"{read} knots read, {unreadable} unreadable; the census has 352152252, the two torus knots with 17 and 19 crossings "
    "that are alternating are not in the files": read == 352152250 and unreadable == 0,
    "Table 2, all entries": computed == printed and set(counts) <= set(printed),
    f"no knot with V = 1: {trivial}": trivial == 0,
    f"Table 1, the names of the knots for 5: {five}": sorted(five) == printed_five,
}
for n in computed:
    print(n, computed[n])
print("knots with V = t^k modulo p, as (p, |k|, crossings): number", dict(sorted(powers.items())))
for text, ok in good.items():
    print("ok     " if ok else "FAILED ", text)
print("THE CENSUS CHECK " + ("AGREES WITH THE PAPER" if all(good.values()) else "FAILED"))
sys.exit(not all(good.values()))
