"""Compares the output of sage_check.sage with temperley_lieb.py on every named link (Section 7).

For each link it compares the number of components, d, k, the level and all integer coefficients of the Jones
polynomial, up to mirror image.
Run: python3 compare_with_sage.py ../outputs/sage_braid.txt > ../outputs/compare_with_sage.txt
"""
import ast
import re
import sys
from named_links import read_words
from temperley_lieb import analyse

text = open(sys.argv[1]).read()
all_equal = True
for name, (n, word) in read_words().items():
    block = re.search(r"^%s \| strands.*?\| components (\d+) .*?\| d (\d+)\n(.*?)coefficients of s\^\(-e0\) V in powers of t: (\[.*?\])" % re.escape(name), text, re.S | re.M)
    if block is None:
        print(name, ": not found in the SageMath output"); all_equal = False; continue
    r = analyse(n, word, exact=False)
    V = r["V"]
    mine = [V.get(e, 0) for e in range(min(V), max(V) + 1, 2)]
    sage = ast.literal_eval(block.group(4))
    k, level = re.search(r"\| k (\d+) \| level (\d+)", block.group(3)).groups()
    equal = (mine in (sage, sage[::-1]) and (r["comps"], r["d"], r["k"], r["weight"])
             == (int(block.group(1)), int(block.group(2)), int(k), int(level)))
    all_equal &= equal
    print(name, ": equal" if equal else ": DIFFERENT")
print("all equal:", all_equal)
