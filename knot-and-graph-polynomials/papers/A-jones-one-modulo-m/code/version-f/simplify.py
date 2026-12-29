"""Simplifies the glued knots of Table 10 with Regina 7.4 and keeps the smallest diagram found.

Run in the SageMath image, from the folder of the paper, with Regina's Python package in pylib:
    sage -python code/version-f/simplify.py [REGINA_FOLDER] > outputs/version-f/simplified.json
Regina's moves are chosen at random, so another run can end with other diagrams. The table prints the size of the stored
diagrams, and verify.py checks that these have the Jones polynomials of the glued knots.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "pylib"))
import regina  # noqa: E402

lines = []
for name, entry in json.loads((ROOT / "outputs/version-f/glued.json").read_text()).items():
    if not name.isdigit():
        continue
    link = regina.Link.fromPD([[edge + 1 for edge in crossing] for crossing in entry["pd"]])
    best = regina.Link(link)
    for _ in range(20 if link.size() < 200 else 5):
        link.simplify()
        if link.size() < best.size():
            best = regina.Link(link)
    print(name, len(entry["pd"]), best.size(), file=sys.stderr, flush=True)
    lines.append(f'"{name}": ' + json.dumps([list(x) for x in best.pdData()], separators=(",", ":")))
print("{" + ",\n".join(lines) + "}")
