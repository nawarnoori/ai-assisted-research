-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
The Jones polynomial of a concrete diagram from a histogram of its states: tools.
-/
import Canon.Lemmas.LinkPoly.JonesTableNat
import Canon.Lemmas.Diagram.LinkOfCode
import OurWork.Divisibility.Algebra

/-!
# The Jones polynomial from a histogram of the states

The library computes, for each of the `2 ^ n` states of a diagram with `n` crossings, the number
`b` of `B`-smoothings and the number `c` of circles, with functions on natural numbers that the
kernel evaluates (`PD.bitCount`, `PD.circlesNat`).  Here the pairs are not kept as a list: the sum
of the powers `B ^ (S * b + c)` over all states is one natural number, whose digits in base `B`
say how many states have each pair.  The sum is formed by halving the range of the states, so a
part of it can also be checked on its own.
-/

open scoped Manifold
open LaurentPolynomial

namespace OurWork.Certificates

open Diagram LinkPoly

/-- The sum of `B ^ (S * b + c)` over the states with the numbers `k, …, k + 2 ^ d - 1`, for the
tables `T`, `W` of a diagram with `n` crossings as in the library's `PD.circlesNat`. -/
def hist (T W n S B : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.pow B (Nat.add (Nat.mul S (PD.bitCount k n)) (PD.circlesNat T W (Nat.mul 4 n) 0 k))
  | d + 1, k => Nat.add (hist T W n S B d k) (hist T W n S B d (Nat.add k (Nat.pow 2 d)))

theorem hist_eq_sum (T W n S B d k : ℕ) : hist T W n S B d k =
    ∑ i ∈ Finset.range (2 ^ d), B ^ (S * PD.bitCount (k + i) n + PD.circlesNat T W (4 * n) 0 (k + i)) := by
  induction d generalizing k with
  | zero => simp [hist]
  | succ d ih =>
    rw [hist, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [Nat.add_eq, Nat.pow_eq, add_assoc]

/-- Two halves of a range of states together. -/
theorem hist_join {T W n S B d k k' h h' H : ℕ} (h1 : hist T W n S B d k = h)
    (h2 : hist T W n S B d k' = h') (hk : k + 2 ^ d = k') (hH : h + h' = H) :
    hist T W n S B (d + 1) k = H := by
  subst hk
  rw [← hH, ← h1, ← h2]
  rfl

theorem tabAux_eq_sum (f : ℕ → ℕ) (b k j : ℕ) :
    tabAux f b k j = ∑ i ∈ Finset.range k, f (j + i) * b ^ i := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [tabAux, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by omega, pow_succ]
      ring
    · simp

/-- A sum over `k < M` of a function of `e k` is read off from the digits of `∑ B ^ e k`. -/
theorem sum_eq_of_digits {R : Type} [CommRing R] (e : ℕ → ℕ) (F : ℕ → R) {M B J H : ℕ}
    (hB : M < B) (hH : ∑ k ∈ Finset.range M, B ^ e k = H) (hJ : H < B ^ J) :
    ∑ k ∈ Finset.range M, F (e k) = ∑ j ∈ Finset.range J, (look H B j : R) * F j := by
  classical
  let cnt : ℕ → ℕ := fun j => ((Finset.range M).filter fun k => e k = j).card
  let J' := max J ((Finset.range M).sup e + 1)
  have hcnt : ∀ j, cnt j < B := fun j =>
    lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (Finset.card_range M).le) hB
  have hsub : (Finset.range M).image e ⊆ Finset.range J' := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have := Finset.le_sup (f := e) hk
    exact Finset.mem_range.mpr (by omega)
  have key : ∀ {A : Type} [CommRing A] (G : ℕ → A),
      ∑ k ∈ Finset.range M, G (e k) = ∑ j ∈ Finset.range J', (cnt j : A) * G j := by
    intro A _ G
    rw [Finset.sum_comp G e, Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun j _ => nsmul_eq_mul _ _
    · intro j _ hj
      have h0 : cnt j = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun k hk hkj => hj (Finset.mem_image.mpr ⟨k, hk, hkj⟩))
      change cnt j • G j = 0
      rw [h0, zero_smul]
  have htab : H = tab cnt B J' := by
    rw [tab, tabAux_eq_sum]
    have h := key (A := ℤ) fun j => (B : ℤ) ^ j
    have h' : ((∑ k ∈ Finset.range M, B ^ e k : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range J', cnt j * B ^ j : ℕ) : ℤ) := by
      push_cast
      exact h
    rw [← hH]
    simpa using Int.natCast_inj.mp h'
  have hlook : ∀ j < J', look H B j = cnt j := fun j hj => by
    rw [htab]
    exact look_tab cnt B J' (fun i _ => hcnt i) hj
  rw [key F]
  symm
  rw [Finset.sum_subset (Finset.range_mono (le_max_left J _))]
  · exact Finset.sum_congr rfl fun j hj => by rw [hlook j (Finset.mem_range.mp hj)]
  · intro j _ hj
    have hj' : J ≤ j := by simpa using hj
    have hBpos : 0 < B := by omega
    have : look H B j = 0 := by
      rw [look_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hJ (Nat.pow_le_pow_right hBpos hj')),
        Nat.zero_mod]
    rw [this, Nat.cast_zero, zero_mul]

theorem list_sum_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (M : ℕ) :
    ((List.range M).map f).sum = ∑ k ∈ Finset.range M, f k := by
  induction M with
  | zero => rfl
  | succ M ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- The digits different from `0` of `H` in base `B` among the first `J`, with their places. -/
def digits (H B J : ℕ) : List (ℕ × ℕ) :=
  (List.range J).filterMap fun j => if look H B j = 0 then none else some (j, look H B j)

theorem sum_digits {R : Type*} [CommRing R] (F : ℕ → R) (H B J : ℕ) :
    ((digits H B J).map fun q => (q.2 : R) * F q.1).sum =
      ∑ j ∈ Finset.range J, (look H B j : R) * F j := by
  rw [← list_sum_range, digits]
  generalize List.range J = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    by_cases h : look H B j = 0 <;> simp [List.filterMap_cons, h]

theorem leastCount_le (τ : ℕ → ℕ) (N m : ℕ) : leastCount τ N m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [leastCount]
    simp only [Nat.add_eq]
    cases walkLeast τ m N m <;> simp <;> omega

theorem circlesNat_le (T W n k : ℕ) : PD.circlesNat T W (4 * n) 0 k ≤ 2 * n := by
  unfold PD.circlesNat
  have := leastCount_le (fun j => PD.smoothNat W k (look T (4 * n) j)) (4 * n) (4 * n)
  change _ / 2 + 0 ≤ _
  omega

/-- **The Jones polynomial from the histogram.**  `E` and `O` are the library's tables of arcs and
directions, `H` is the histogram of all states and `L` the list of its digits. -/
theorem pow_mul_jones_of_hist (D : PD) (E : List (ℕ × ℕ)) (O : List Bool) {n p m S B J H : ℕ}
    {L : List (ℕ × ℕ)}
    (h : (∀ d, D.edge d = D.edgeOfTable E d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.edgeOfTable E d) = !PD.outOfTable O d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.opp d) = !PD.outOfTable O d) ∧
      D.componentsOf (D.edgeOfTable E) = 1 ∧ D.numCrossings = n ∧
      (Finset.univ.filter fun c : D.Crossing =>
        ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = true).card = p ∧
      (Finset.univ.filter fun c : D.Crossing =>
        ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = false).card = m ∧
      D.loops = 0)
    (hS : 2 * n < S) (hB : 2 ^ n < B)
    (hH : hist (D.arcNat E) D.overNat n S B n 0 = H) (hJ : H < B ^ J) (hL : digits H B J = L)
    (o : D.Orientation) :
    (T 1 : ℤ[T;T⁻¹]) ^ (2 * m + 2 * n) * jones D o = (-1) ^ n * T 1 ^ p *
      (L.map fun q => (q.2 : ℤ[T;T⁻¹]) *
        ((T 1 : ℤ[T;T⁻¹]) ^ (q.1 / S + (2 * n - (q.1 % S - 1))) *
          (-T 1 ^ 2 - 1) ^ (q.1 % S - 1))).sum := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hle : ∀ q ∈ D.profileNat E (2 ^ D.numCrossings), q.2 - 1 ≤ 2 * n := by
    intro q hq
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    have := circlesNat_le (D.arcNat E) D.overNat n k
    simp only [h5, h8]
    omega
  rw [pow_mul_jones_of_natTables D E O ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩ hle o]
  congr 1
  let F : ℕ → ℤ[T;T⁻¹] := fun j => (T 1 : ℤ[T;T⁻¹]) ^ (j / S + (2 * n - (j % S - 1))) *
    (-T 1 ^ 2 - 1) ^ (j % S - 1)
  let e : ℕ → ℕ := fun k => S * PD.bitCount k n + PD.circlesNat (D.arcNat E) D.overNat (4 * n) 0 k
  have hsum : ∑ k ∈ Finset.range (2 ^ n), B ^ e k = H := by
    rw [← hH, hist_eq_sum]
    simp only [zero_add, e]
  have hF := sum_eq_of_digits e F hB hsum hJ
  rw [← sum_digits F, hL] at hF
  refine Eq.trans ?_ hF
  rw [PD.profileNat, List.map_map, list_sum_range, h5]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := circlesNat_le (D.arcNat E) D.overNat n k
  have hd : e k / S = PD.bitCount k n := by
    simp only [e]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hm : e k % S = PD.circlesNat (D.arcNat E) D.overNat (4 * n) 0 k := by
    simp only [e]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [Function.comp_apply, F, hd, hm, h5, h8]

/-- A code with one component is a diagram, with any of its orientations, of a knot in `ℝ³`, and
of the image of this knot in the 3-sphere. -/
theorem exists_knot_of_code (P : PD) (h : P.numComponentsB = 1) (o : P.Orientation) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      P.IsDiagramOf o L ∧ P.IsDiagramOfSphere o L.toSphere := by
  obtain ⟨k, L, hL⟩ := PD.exists_isDiagramOf P o
  obtain rfl : k = 1 := hL.numComponents_eq.symm.trans h
  exact ⟨L, hL, L, Knot.Link.IsotopicB.refl _, hL⟩

/-- The map of the darts given by a table of arcs, for a diagram with `n + 1` crossings. -/
def tableEdge (n : ℕ) (t : List (ℕ × ℕ)) (d : Fin (n + 1) × ZMod 4) : Fin (n + 1) × ZMod 4 :=
  let q := t.getD (PD.dartNumber d) (0, 0)
  (Fin.ofNat (n + 1) q.1, (q.2 : ZMod 4))

end OurWork.Certificates
