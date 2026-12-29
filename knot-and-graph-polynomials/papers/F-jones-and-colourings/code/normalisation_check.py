"""Checks of the normalisation in the formula of Mullins and Garoufalidis (Section 7).

Usage: python3 normalisation_check.py PATH_TO_COMPILED_jones_near_minus_one
For a knot, V = sum q_j y^j with y = (t+1)/t, so V(-1) = q_0 and V'(-1) = -q_1.
(a) Lens spaces: the double cover of the 2-bridge knot K(p, q) is L(p, q), with Walker invariant
    -s(q, p) (Dedekind sum) up to orientation. Mullins: lambda_W = sign/4 - V'(-1) / (6 V(-1)).
    So |q_1 / (6 q_0)| must be |sign|/4 - s(q, p) or |sign|/4 + s(q, p).
(b) First Betti number positive: Garoufalidis gives |V'(-1)| = 12 |lambda|, lambda in Lescop's normalisation.
    Lescop: b_1 = 1: lambda = Delta''(1)/2 - |Tors|/12;  b_1 = 2: lambda = -|Tors| * lk(gamma, gamma+).
    T(4,4): circle bundle over the torus with Euler number 2:  |lambda| = 1, so |c_1| = 12.
    T(3,6): circle bundle over the torus with Euler number 1:  |lambda| = 1, so |c_1| = 12.
    Pretzel link P(2,3,6,-1): the cover is 0-surgery on the trefoil: 12 lambda = 12 a_2 - 1 = 11.
    Split union of a knot K and an unknot: lambda = -det(K)/12, so |c_1| = det(K).
"""
import sys, subprocess, re
from fractions import Fraction as F
def saw(x):
    x = x - (x // 1)
    return F(0) if x == 0 else x - F(1, 2)
def ded(h, k):
    return sum(saw(F(i, k)) * saw(F(h * i, k)) for i in range(1, k))
words = [("T2_5 2 " + "1 " * 5, (5, 1, 4)), ("T2_7 2 " + "1 " * 7, (7, 1, 6)), ("T2_9 2 " + "1 " * 9, (9, 1, 8)),
         ("T2_11 2 " + "1 " * 11, (11, 1, 10)), ("K5_2 3 1 1 1 2 -1 2", (7, 2, 2)), ("K6_1 4 1 1 2 -1 -3 2 -3", (9, 2, 0)),
         ("fig8 3 1 -2 1 -2", (5, 2, 0)),
         ("T4_4 4 " + "1 2 3 " * 4, None), ("T3_6 3 " + "1 2 " * 6, None),
         ("pretzel_2_3_6_-1 Z8 1 1 3 3 3 5 5 5 5 5 5 -7", None), ("trefoil_and_unknot 3 1 1 1", None), ("fig8_and_unknot 4 1 -2 1 -2", None)]
out = subprocess.run([sys.argv[1], "1"], input="\n".join(w for w, _ in words) + "\n", capture_output=True, text=True).stdout
for (w, info), line in zip(words, out.strip().split("\n")):
    m = re.match(r"(\S+) .* d=(\d+) nu=(\d+) r=(-?\d+) q=\[(.*?)\]", line)
    q = [int(x) for x in m.group(5).split(",")]
    if info:
        p, qq, sg = info
        val = abs(F(q[1], 6 * q[0]))
        s = ded(qq, p)
        print("%-18s V(-1) = %d, q_1 = %d, |q_1/(6 q_0)| = %s; |sign|/4 = %s, Dedekind sum s(%d,%d) = %s; agrees: %s" % (
            m.group(1), q[0], q[1], val, F(sg, 4), qq, p, s, val in (abs(F(sg, 4) - s), abs(F(sg, 4) + s))))
    else:
        print("%-18s first Betti number %s, c_0 = %d, |c_1| = %d" % (m.group(1), m.group(3), q[0], abs(q[1])))
