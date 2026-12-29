"""Turns the knot signatures printed in paper.tex into planar diagram codes with Regina 7.4.

Run in the SageMath image, from the folder of the paper, with Regina's Python package in pylib:
    sage -python code/version-f/read_codes.py > outputs/version-f/codes.json
The order of the crossings in these codes is the one to which all crossing numbers in glued_knots.py refer.
Used for Tables 1, 3, 9 and 10 and Section 15.2. Two knots of Section 15.2 that have no signature elsewhere in the
paper are read from the block "sums signatures".
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "pylib"))
import regina  # noqa: E402

text = (ROOT / "paper.tex").read_text()


def block(name):
    return re.search(r"% ?BEGIN GENERATED " + name + r"\n(.*?)% ?END GENERATED", text, re.S).group(1)


found = {}
for name in ("sigs_small_homfly", "sigs_rule_j", "four signatures", "sums signatures"):
    for knot, signature in re.findall(r"^(\d\dnh_\d+) +(\S+)$", block(name), re.M):
        found[knot] = signature
for letter, knot, signature in re.findall(r"^([a-g])  (\d\dnh_\d+)  (\S+)$", block("compare_key"), re.M):
    found[letter] = found[knot] = signature
for name, signature in re.findall(r"^(Q_4'+) +from \S+\n +(\S+)$", block("compare_key"), re.M):
    found[name] = signature
for number, signature in re.findall(r"^ *(\d+) (\S+)$", block("outside signatures"), re.M):
    found["outside " + number] = signature
for number, signature in re.findall(r"^\((\d)\)  (\S+)$", block("sigs_six"), re.M):
    found["six " + number] = signature
codes = {}
for name, signature in found.items():
    link = regina.Link.fromSig(signature)
    codes[name] = [list(x) for x in link.pdData()]
codes["M"] = [list(map(int, x)) for x in re.findall(r"\((\d+),(\d+),(\d+),(\d+)\)", block("pd_M"))]
codes["16nh_0186985"] = [list(map(int, x)) for x in re.findall(r"\[(\d+),(\d+),(\d+),(\d+)\]", block("pd 16nh_0186985"))]
braids = {}
for name, words in re.findall(r"^a_(\d) \(\d+ letters\):\n((?:[-\d ]+\n)+)", block("braids_a"), re.M):
    braids["a_" + name] = [int(x) for x in words.split()]
braids["beta"] = [int(x) for x in re.findall(r"-?\d+", block("braid171"))]
print("{" + ",\n".join(f"{json.dumps(k)}: {json.dumps(v, separators=(',', ':'))}" for k, v in {**codes, "braids": braids}.items()) + "}")
