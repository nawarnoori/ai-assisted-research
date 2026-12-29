"""Draws Figure 1, the 17-crossing diagram of 17nh_1956596, as TikZ code, and checks the drawing against the code.

Run in the SageMath image, from the folder of the paper:
    sage -python code/version-f/draw_figure.py > outputs/version-f/figure-1.tex
The text of the figure in paper.tex is this output. SageMath lays the diagram out with horizontal and vertical lines and
leaves a gap in the lower strand at each crossing. The check reads the lines back, follows the curve, and compares the
sequence of crossings and of upper and lower passages, and the signs of the crossings, with the printed code.
"""
import json
import sys
from pathlib import Path

from sage.all import Link

ROOT = Path(__file__).resolve().parents[2]
code = json.loads((ROOT / "outputs/version-f/figure-1-code.json").read_text())
GAP = 0.2
graphics = Link(code).plot(gap=GAP, solver=None)
pieces = []                                              # polylines, each with its ends at gaps
for item in graphics:
    if hasattr(item, "xdata"):
        points = list(zip(item.xdata, item.ydata))
    else:                                                # a rounded corner: its control point is the corner
        points = [p for part in item.path for p in part]
    points = [(round(float(x), 4), round(float(y), 4)) for x, y in points]
    pieces.append([p for k, p in enumerate(points) if k == 0 or p != points[k - 1]])

# Join the polylines that share an end, where no gap is.
joined = True
while joined:
    joined = False
    for i, a in enumerate(pieces):
        for j, b in enumerate(pieces):
            if i != j:
                for x in (a, a[::-1]):
                    for y in (b, b[::-1]):
                        if x[-1] == y[0] and not joined:
                            pieces = [p for k, p in enumerate(pieces) if k not in (i, j)] + [x + y[1:]]
                            joined = True
        if joined:
            break
if len(pieces) != len(code):
    sys.exit(f"{len(pieces)} arcs were found, {len(code)} are expected")
# Keep only the corners.
pieces = [[q for m, q in enumerate(p) if not 0 < m < len(p) - 1 or (p[m - 1][0] == q[0]) != (q[0] == p[m + 1][0])] for p in pieces]


def close(p, q):
    return abs(p[0] - q[0]) + abs(p[1] - q[1]) < 1e-3


ends = [(i, side, p[0 if side == 0 else -1], p[1 if side == 0 else -2]) for i, p in enumerate(pieces) for side in (0, 1)]
partner, crossing_at = {}, {}
for i, s, end, before in ends:                           # the gap continues the last line straight on
    dx, dy = [(u > v) - (u < v) for u, v in zip(end, before)]
    for j, r, other, after in ends:
        ex, ey = [(u > v) - (u < v) for u, v in zip(other, after)]
        far = (other[0] - end[0]) * dx + (other[1] - end[1]) * dy
        if (ex, ey) == (-dx, -dy) and abs((other[0] - end[0]) * dy) + abs((other[1] - end[1]) * dx) < 1e-3 and 0 < far < 2.5 * GAP + 1e-3:
            partner[i, s] = (j, r)
            crossing_at[i, s] = ((end[0] + other[0]) / 2, (end[1] + other[1]) / 2)
assert len(partner) == 2 * len(pieces)
centres = []
for c in crossing_at.values():
    if not any(close(c, d) for d in centres):
        centres.append(c)
assert len(centres) == len(code)

# Walk along the curve: at each passage the crossing, upper or lower, and the direction.
passages, i, s = [], 0, 1
while True:
    line = pieces[i] if s == 1 else pieces[i][::-1]
    for (x0, y0), (x1, y1) in zip(line, line[1:]):
        dx, dy = (x1 > x0) - (x1 < x0), (y1 > y0) - (y1 < y0)
        on = [((cx - x0) * dx + (cy - y0) * dy, k) for k, (cx, cy) in enumerate(centres)
              if abs((cx - x0) * dy) + abs((cy - y0) * dx) < 1e-3 and 1e-3 < (cx - x0) * dx + (cy - y0) * dy < abs(x1 - x0) + abs(y1 - y0) - 1e-3]
        passages += [(k, "over", (dx, dy)) for _, k in sorted(on)]
    k = next(k for k, c in enumerate(centres) if close(c, crossing_at[i, s]))
    passages.append((k, "under", (dx, dy)))
    i, r = partner[i, s]
    s = 1 - r
    if (i, s) == (0, 1):
        break
if len(passages) != 2 * len(code):
    print(len(passages), centres, *pieces, sep="\n", file=sys.stderr)
    sys.exit("the walk along the curve does not pass every crossing twice")


def signs(passes):
    out = {}
    for k, kind, d in passes:
        out.setdefault(k, {})[kind] = d
    return {k: d["over"][0] * d["under"][1] - d["over"][1] * d["under"][0] for k, d in out.items()}


drawn_sign = signs(passages)
drawn = [(k, kind, drawn_sign[k]) for k, kind, _ in passages]
n, sequence = 2 * len(code), {}
for k, (a, b, c, d) in enumerate(code):                  # lower strand enters at a; the upper one at d (positive) or at b
    positive = b % n + 1 != d and d % n + 1 == b
    sequence[a] = (k, "under", 1 if positive else -1)
    sequence[d if positive else b] = (k, "over", 1 if positive else -1)
printed = [sequence[e] for e in range(1, n + 1)]


def normal(word):
    names = {}
    return [(names.setdefault(k, len(names)), kind, sign) for k, kind, sign in word]


matches = [r for w in (drawn, drawn[::-1]) for r in range(n) if normal(w[r:] + w[:r]) == normal(printed)]
if not matches:
    sys.exit("the drawing does not have the printed code")
print("the drawing has the printed code: the same crossings in the same order, upper and lower, with the same signs", file=sys.stderr)
print("\\begin{tikzpicture}[scale=0.6,line width=0.9pt,line join=round,rounded corners=2pt]")
for p in sorted(pieces):
    print("\\draw " + "--".join(f"({x:g},{y:g})" for x, y in p) + ";")
print("\\end{tikzpicture}")
