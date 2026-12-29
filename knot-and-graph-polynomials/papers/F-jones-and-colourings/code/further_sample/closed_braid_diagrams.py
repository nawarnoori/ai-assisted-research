"""Turns braid words (lines: name n letters...) into diagrams of the closed braids for second_bracket.cpp.

n nested cups, the crossings on the first n of the 2n strands, and n nested caps.
Usage: python3 closed_braid_diagrams.py < words > diagrams
"""
import sys

for line in sys.stdin:
    name, n, *letters = line.split()
    n = int(n)
    print(name + " :", *["U%d" % i for i in range(1, n + 1)], *["%+d" % int(a) for a in letters], *["N%d" % i for i in range(n, 0, -1)])
