"""Manchon's K(r,s;alpha,beta) and L'(r,s;alpha,beta): own bracket; the diagram is built by the function manchon() of the package's verify.py (compared by eye with the figures on pp. 17-18)."""
import re, sys
from R19_lib import *
src = open("release/papers/C-end-coefficients/verify.py").read()
a = src.index("def manchon("); b = src.index("def components(", a); ns = {}; exec(src[a:b], ns)
def norm(pd): return [tuple(x) for x in pd]
for r, s, al, be in ((2,2,2,2),(3,2,2,2),(2,3,2,2),(3,3,2,2),(4,3,2,2),(2,2,3,2),(2,2,2,3),(2,2,4,3),(3,4,3,3),(5,2,2,4)):
    D = norm(ns["manchon"](r, s, al, be)); span, hi, lo, B = ends(D); c = len(D)
    M, m = c + 2 * sA(D) - 2, -c - 2 * sB(D) + 2; top, low = max(B), min(B)
    mir = [(x[1], x[2], x[3], x[0]) for x in D]
    pr_top, pr_low = 7*r + 5*s + 3*al + be + 3, -5*r - 7*s - al - 3*be - 5
    if M != pr_top: M, m, top, low, hi, lo = -m, -M, -low, -top, lo, hi     # other mirror image
    print(f"r={r} s={s} alpha={al} beta={be}: c={c} (3(r+s)+a+b+5={3*(r+s)+al+be+5}) components {components(D)} genus {genus2(D)//2}; M,m = {M},{m}; printed exponents {pr_top},{pr_low}; "
          f"true highest and lowest {top},{low}; true span {top-low}, printed span {12*(r+s)+4*(al+be)+8}; ends {hi},{lo}; c - span V = {c-(top-low)//4}")
