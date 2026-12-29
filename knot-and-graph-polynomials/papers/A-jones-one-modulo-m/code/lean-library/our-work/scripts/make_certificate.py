# Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
"""Write a Lean certificate file for the Jones polynomial of a knot given by a PD code.

    python3 make_certificate.py NAME 'PD as a Python list' OUTPUT.lean [--mirror] [--search N]
                                [--seed S] [--depth D] [--no-order]

The crossings are renumbered so that the library's circle counter takes few steps: for each dart
it walks along the circle until it meets a dart with a smaller number, so the cost depends on
the numbering. The number of states (2^n) does not depend on it. The search exchanges crossings,
and turns them by half a turn, and keeps a change when the number of steps on a fixed sample of
states does not grow.
--mirror exchanges over and under at every crossing.
--depth D splits the sum over the states into 2^(n-D) theorems with 2^D states each.
--module M (with --depth) writes each of these theorems to a file of its own, so that each is
checked by its own Lean process, which gives its memory back, and finished parts are kept.
"""
import argparse, ast, random
from math import comb

ap = argparse.ArgumentParser()
ap.add_argument("name"); ap.add_argument("pd"); ap.add_argument("output")
ap.add_argument("--mirror", action="store_true"); ap.add_argument("--no-order", action="store_true")
ap.add_argument("--search", type=int, default=3000); ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--depth", type=int)
ap.add_argument("--module", help="Lean module of the output; the parts then go to files MODULE/PartNNN.lean of their own")
a = ap.parse_args()
X = ast.literal_eval(a.pd)
n = len(X)
rnd = random.Random(a.seed)


def tables(order, turn):
    """arcs and directions as lists indexed by 4 c + i, for the given numbering"""
    ends, out = {}, []
    for c, old in enumerate(order):
        lab = X[old]
        d3 = lab[3] == lab[1] % (2 * n) + 1
        o = [False, not d3, True, d3]
        for i in range(4):
            j = (i + 2 * turn[c]) % 4
            ends.setdefault(lab[j], []).append(4 * c + i)
            out.append(o[j])
    arc = [0] * (4 * n)
    for x, y in ends.values():
        arc[x], arc[y] = y, x
    return arc, out


over = 2 ** n - 1 if a.mirror else 0  # overNat: digit 1 when the strand 0-2 is over


def state(arc, k, count_steps=False):
    w = over ^ k
    t = [arc[j] ^ (1 + 2 * ((w >> (arc[j] >> 2)) & 1)) for j in range(4 * n)]
    # tau(j) = smooth(edge j)
    steps = cyc = 0
    if count_steps:
        for s in range(4 * n):
            b = s
            while True:
                steps += 1
                if b < s:
                    break
                b = t[b]
                if b == s:
                    break
        return steps
    seen = bytearray(4 * n)
    for s in range(4 * n):
        if not seen[s]:
            cyc += 1
            b = s
            while not seen[b]:
                seen[b] = 1
                b = t[b]
    return cyc // 2


sample = [rnd.getrandbits(n) for _ in range(60)]
cost = lambda o, t: sum(state(tables(o, t)[0], k, True) for k in sample)
order, turn = list(range(n)), [0] * n
start = best = cost(order, turn)
if not a.no_order:
    for _ in range(a.search):
        o, t = order[:], turn[:]
        i, j = rnd.randrange(n), rnd.randrange(n)
        r = rnd.random()
        if r < .45:
            o[i], o[j] = o[j], o[i]; t[i], t[j] = t[j], t[i]
        elif r < .8:
            o.insert(j, o.pop(i)); t.insert(j, t.pop(i))
        else:
            t[i] ^= 1
        c = cost(o, t)
        if c <= best:
            order, turn, best = o, t, c
print(f"steps per state on the sample: {start/60:.1f} before, {best/60:.1f} after")

arc, out = tables(order, turn)
hist = {}
for k in range(2 ** n):
    key = (bin(k).count("1"), state(arc, k))
    hist[key] = hist.get(key, 0) + 1
S, w = 2 * n + 1, n + 1
B = 2 ** w
digits = sorted((S * b + c, m) for (b, c), m in hist.items())
J = digits[-1][0] + 1
pos = sum(((out[4 * c] == out[4 * c + 1]) != (not a.mirror)) for c in range(n))
neg = n - pos
# x^(2 neg + 2n) V = (-1)^n x^pos sum m x^(b + 2n - (c-1)) (-x^2 - 1)^(c-1)
poly = {}
for (b, c), m in hist.items():
    r = c - 1
    for i in range(r + 1):
        e = pos + b + 2 * n - r + 2 * i
        poly[e] = poly.get(e, 0) + (-1) ** (n + r) * m * comb(r, i)
poly = {e: v for e, v in sorted(poly.items()) if v}
V = {e - 2 * neg - 2 * n: v for e, v in poly.items()}
print("V (exponents of T = t^(1/2)):", V, "positive", pos, "negative", neg)


def show(p, var):
    s = ""
    for e, v in sorted(p.items()):
        body = var(e) if abs(v) == 1 else f"{abs(v)} * {var(e)}"
        s += (" - " if v < 0 else " + " if s else "") + body
    return s.strip() if not s.startswith(" - ") else "-" + s[3:]


T = lambda e: f"T {e}" if e >= 0 else f"T ({e})"
N = a.name
E = ", ".join(f"({x // 4}, {x % 4})" for x in arc)
O = ", ".join("true" if x else "false" for x in out)
D = ", ".join(f"({x}, {y})" for x, y in digits)
H = sum(m * B ** j for j, m in digits)
kern = "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
depth = a.depth if a.depth is not None else n


def H_part(d, k):
    h = 0
    for i in range(k, k + 2 ** d):
        h += B ** (S * bin(i).count("1") + state(arc, i))
    return h


L = []
P = L.append
split = a.module and depth < n
IMPORTS = ""
TDEF = f"/-- The arcs as one number. -/\ndef T₀ : ℕ := {sum(x * (4 * n) ** i for i, x in enumerate(arc))}\n\n"
if split:
    IMPORTS = f"import {a.module}.Data\n" + "".join(f"import {a.module}.Part{i:03d}\n" for i in range(2 ** (n - depth)))
P(f"""/-
The Jones polynomial of the diagram `{N}`, checked by the kernel.  Written by
our-work/scripts/make_certificate.py; do not edit by hand.
-/
import OurWork.Certificates.Tools
{IMPORTS}
open Diagram LinkPoly LaurentPolynomial OurWork.Certificates

namespace OurWork.Certificates.{N}

/-- The arcs: the entry `4 c + i` is the dart joined to the dart `(c, i)`. -/
def arcs : List (ℕ × ℕ) :=
  [{E}]

/-- Whether the strand leaves the crossing `c` at the dart `(c, i)`. -/
def dirs : List Bool :=
  [{O}]

{kern}instance planar : Fact (IsPlanarPairing (tableEdge {n-1} arcs)) := ⟨by decide +kernel⟩

{kern}/-- The planar diagram code, with {n} crossings. -/
def code : PD where
  numCrossings := {n}
  edge := tableEdge {n-1} arcs
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver := PD.overOfOdd fun _ => {'false' if a.mirror else 'true'}
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

{'' if split else TDEF}{kern}theorem T₀_eq : code.arcNat arcs = T₀ := by decide +kernel

{kern}theorem overNat_eq : code.overNat = {over} := by decide +kernel
""")
if depth < n:
    parts = [H_part(depth, i << depth) for i in range(2 ** (n - depth))]
    if split:
        import os
        dirn = a.output[:-len(".lean")]
        os.makedirs(dirn, exist_ok=True)
        head = f"/-\nPart of the certificate `{N}`.  Written by our-work/scripts/make_certificate.py.\n-/\n"
        open(f"{dirn}/Data.lean", "w").write(
            f"{head}import OurWork.Certificates.Tools\n\nnamespace OurWork.Certificates.{N}\n\n{TDEF}end OurWork.Certificates.{N}\n")
        for i, h in enumerate(parts):
            open(f"{dirn}/Part{i:03d}.lean", "w").write(
                f"{head}import {a.module}.Data\n\nnamespace OurWork.Certificates.{N}\n\n{kern}theorem part{i} : hist T₀ {over} {n} {S} {B} {depth} {i << depth} =\n    {h} := by decide +kernel\n\nend OurWork.Certificates.{N}\n")
    for i, h in enumerate([] if split else parts):
        P(f"{kern}theorem part{i} : hist T₀ {over} {n} {S} {B} {depth} {i << depth} =\n    {h} := by decide +kernel\n")
    lev, d = parts, depth
    names = [f"part{i}" for i in range(len(parts))]
    while len(lev) > 1:
        new, nn = [], []
        for i in range(0, len(lev), 2):
            nm = f"join{d+1}_{i//2}"
            h = lev[i] + lev[i + 1]
            P(f"theorem {nm} : hist T₀ {over} {n} {S} {B} {d+1} {(i//2) << (d+1)} =\n    {h} :=\n  hist_join {names[i]} {names[i+1]} (by decide +kernel) (by decide +kernel)\n")
            new.append(h); nn.append(nm)
        lev, names, d = new, nn, d + 1
    P(f"theorem hist_all : hist T₀ {over} {n} {S} {B} {n} 0 =\n    {H} := {names[0]}\n")
else:
    P(f"{kern}/-- The histogram of all {2**n} states. -/\ntheorem hist_all : hist T₀ {over} {n} {S} {B} {n} 0 =\n    {H} := by decide +kernel\n")
P(f"""/-- The digits of the histogram: (place, number of states). -/
def counts : List (ℕ × ℕ) :=
  [{D}]

{kern}theorem digits_eq : digits
    {H} {B} {J} = counts := by decide +kernel

{kern}theorem numComponents_eq : code.numComponentsB = 1 :=
  (code.numComponents_eq_componentsOf (e := code.edgeOfTable arcs) (by decide +kernel)).trans
    (by decide +kernel)

{kern}/-- The Jones polynomial of the code, for every orientation. -/
theorem jones_eq (o : code.Orientation) : jones code o =
    {show(V, T)} := by
  have h := pow_mul_jones_of_hist code arcs dirs (n := {n}) (p := {pos}) (m := {neg}) (S := {S}) (B := {B})
    (J := {J}) (L := counts) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [T₀_eq, overNat_eq]; exact hist_all) (by decide +kernel) digits_eq o
  have hQ : ∀ x : ℤ[T;T⁻¹], (-1) ^ {n} * x ^ {pos} * (counts.map fun q => (q.2 : ℤ[T;T⁻¹]) *
      (x ^ (q.1 / {S} + (2 * {n} - (q.1 % {S} - 1))) * (-x ^ 2 - 1) ^ (q.1 % {S} - 1))).sum =
      {show(poly, lambda e: f"x ^ {e}")} := by
    intro x
    simp only [counts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
    ring
  refine (IsUnit.pow (2 * {neg} + 2 * {n}) (isUnit_T (R := ℤ) 1)).mul_left_cancel (h.trans ?_)
  rw [hQ]
  simp only [T_pow, mul_add, mul_sub, mul_neg, mul_left_comm _ (OfNat.ofNat _ : ℤ[T;T⁻¹]), ← T_add]
  norm_num

end OurWork.Certificates.{N}
""")
open(a.output, "w").write("\n".join(L))
