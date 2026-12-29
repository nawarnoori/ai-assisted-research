-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The Jones polynomial of the diagram `Knot12n237`, checked by the kernel.  Written by
our-work/scripts/make_certificate.py; do not edit by hand.
-/
import OurWork.Certificates.Tools

open Diagram LinkPoly LaurentPolynomial OurWork.Certificates

namespace OurWork.Certificates.Knot12n237

/-- The arcs: the entry `4 c + i` is the dart joined to the dart `(c, i)`. -/
def arcs : List (ℕ × ℕ) :=
  [(4, 3), (8, 3), (5, 3), (6, 0), (4, 1), (9, 0), (10, 1), (10, 0), (8, 1), (7, 1), (5, 0), (8, 2), (6, 3), (11, 0), (11, 3), (4, 0), (3, 3), (1, 0), (8, 0), (0, 0), (2, 2), (6, 2), (6, 1), (0, 2), (0, 3), (5, 2), (5, 1), (3, 0), (9, 3), (2, 1), (10, 3), (10, 2), (4, 2), (2, 0), (2, 3), (0, 1), (1, 1), (11, 2), (11, 1), (7, 0), (1, 3), (1, 2), (7, 3), (7, 2), (3, 1), (9, 2), (9, 1), (3, 2)]

/-- Whether the strand leaves the crossing `c` at the dart `(c, i)`. -/
def dirs : List Bool :=
  [false, true, true, false, true, false, false, true, false, false, true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, false, true, false, false, true, false, true, true, false, false, true, true, false]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
instance planar : Fact (IsPlanarPairing (tableEdge 11 arcs)) := ⟨by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The planar diagram code, with 12 crossings. -/
def code : PD where
  numCrossings := 12
  edge := tableEdge 11 arcs
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver := PD.overOfOdd fun _ => true
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

/-- The arcs as one number. -/
def T₀ : ℕ := 154252225059133662153010631424757762872676833659434573823365314714964408027207075

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem T₀_eq : code.arcNat arcs = T₀ := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem overNat_eq : code.overNat = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The histogram of all 4096 states. -/
theorem hist_all : hist T₀ 0 12 25 8192 12 0 =
    25746173699823107423904097543683425062187874240102983771343817387534315002203797951327640865570550846530166513363796259482021139305894270022349093357721135435661272251868327620129910502154246268200375946700856888198127882142971184014084440549246839152531919754130398528960143880452639165739932704620702207654697137558438965322644520316739538871639503369846895893355459481890399552427459208363703799402153497075619269441634285166451181023646438933449925406618648679518684946055970327897408707687497439604683587085328107078005044953870948212983457665637557030388652764553012832571320575810876302984983035563747934408847520604642107991155497131225388105499373506316015555355911793407099225272983246488591205529890695054074806776832068347421118520804871808353251563676966080671932645552138059819084592498719336409146592498134793482624401937609520673316713881112680816748609842898071037928414360650674356184815744549415545432392897994725976368104480504533078217485141151625906519679037932462777972254287468248899503192613931522827434888009931019888929203663761604961150437692656757727275844657394686546541312125180900640613331482869381975371829551576464301154309593589909611620823680060105519367982531215360 := by decide +kernel

/-- The digits of the histogram: (place, number of states). -/
def counts : List (ℕ × ℕ) :=
  [(5, 1), (29, 10), (31, 2), (53, 36), (55, 29), (57, 1), (77, 58), (79, 139), (81, 23), (101, 39), (103, 301), (105, 148), (107, 7), (127, 317), (129, 401), (131, 73), (133, 1), (151, 112), (153, 535), (155, 258), (157, 19), (177, 262), (179, 437), (181, 91), (183, 2), (203, 279), (205, 200), (207, 16), (229, 170), (231, 49), (233, 1), (255, 61), (257, 5), (281, 12), (307, 1)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem digits_eq : digits
    25746173699823107423904097543683425062187874240102983771343817387534315002203797951327640865570550846530166513363796259482021139305894270022349093357721135435661272251868327620129910502154246268200375946700856888198127882142971184014084440549246839152531919754130398528960143880452639165739932704620702207654697137558438965322644520316739538871639503369846895893355459481890399552427459208363703799402153497075619269441634285166451181023646438933449925406618648679518684946055970327897408707687497439604683587085328107078005044953870948212983457665637557030388652764553012832571320575810876302984983035563747934408847520604642107991155497131225388105499373506316015555355911793407099225272983246488591205529890695054074806776832068347421118520804871808353251563676966080671932645552138059819084592498719336409146592498134793482624401937609520673316713881112680816748609842898071037928414360650674356184815744549415545432392897994725976368104480504533078217485141151625906519679037932462777972254287468248899503192613931522827434888009931019888929203663761604961150437692656757727275844657394686546541312125180900640613331482869381975371829551576464301154309593589909611620823680060105519367982531215360 8192 308 = counts := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numComponents_eq : code.numComponentsB = 1 :=
  (code.numComponents_eq_componentsOf (e := code.edgeOfTable arcs) (by decide +kernel)).trans
    (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The Jones polynomial of the code, for every orientation. -/
theorem jones_eq (o : code.Orientation) : jones code o =
    2 * T 4 - 4 * T 6 + 8 * T 8 - 10 * T 10 + 12 * T 12 - 12 * T 14 + 10 * T 16 - 8 * T 18 + 4 * T 20 - 2 * T 22 + T 24 := by
  have h := pow_mul_jones_of_hist code arcs dirs (n := 12) (p := 10) (m := 2) (S := 25) (B := 8192)
    (J := 308) (L := counts) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [T₀_eq, overNat_eq]; exact hist_all) (by decide +kernel) digits_eq o
  have hQ : ∀ x : ℤ[T;T⁻¹], (-1) ^ 12 * x ^ 10 * (counts.map fun q => (q.2 : ℤ[T;T⁻¹]) *
      (x ^ (q.1 / 25 + (2 * 12 - (q.1 % 25 - 1))) * (-x ^ 2 - 1) ^ (q.1 % 25 - 1))).sum =
      2 * x ^ 32 - 4 * x ^ 34 + 8 * x ^ 36 - 10 * x ^ 38 + 12 * x ^ 40 - 12 * x ^ 42 + 10 * x ^ 44 - 8 * x ^ 46 + 4 * x ^ 48 - 2 * x ^ 50 + x ^ 52 := by
    intro x
    simp only [counts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
    ring
  refine (IsUnit.pow (2 * 2 + 2 * 12) (isUnit_T (R := ℤ) 1)).mul_left_cancel (h.trans ?_)
  rw [hQ]
  simp only [T_pow, mul_add, mul_sub, mul_neg, mul_left_comm _ (OfNat.ofNat _ : ℤ[T;T⁻¹]), ← T_add]
  norm_num

end OurWork.Certificates.Knot12n237
