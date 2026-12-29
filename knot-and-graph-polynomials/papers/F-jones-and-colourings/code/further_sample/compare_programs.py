"""Compares the outputs of jones_near_minus_one.rs and second_bracket.cpp on the further sample (Remark 5.6 of the paper).

For every word the number of components, d, the level and k must agree. The first program computes twelve
coefficients and writes k=-1 if all of them are divisible by 3, that is, if k is at least 12. The program also tests the two statements of the
remark with the second output alone: no link with d = 4 has rho = 1, and the level is at least 5 if d is at least 5.
Usage: python3 compare_programs.py FIRST_OUTPUT SECOND_OUTPUT
"""
import collections
import re
import sys

first = {}
for line in open(sys.argv[1]):
    m = re.search(r"comps=(\d+) d=(\d+) .*level=(\d+) k=(-?\d+)", line)
    first[line.split()[0]] = tuple(int(x) for x in m.groups())
second, table, exceptions = {}, collections.Counter(), 0
for line in open(sys.argv[2]):
    f = line.rstrip("\n").split("\t")
    name, components, d, level, k, rho = f[0].strip(), int(f[2]), int(f[3]), int(f[5]), int(f[6]), f[7]
    second[name] = (components, d, level, k if k < 12 else -1)
    table["d = 4, rho = " + rho if d == 4 else "d = %d, level %d" % (d, level)] += 1
    exceptions += (d == 4 and rho not in ("0", "-1")) or (d >= 5 and level < 5)
same = sum(first[name] == second.get(name) for name in first)
print("words: %d and %d; words with equal components, d, level and k: %d" % (len(first), len(second), same))
for label in sorted(table):
    print("second program: %s: %d words" % (label, table[label]))
print("second program: words with d = 4 and rho = 1, or with d at least 5 and level below 5: %d" % exceptions)
