-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Consequences of Result 16 for connected sums, crossing numbers and determinants: proofs.
-/
import OurWork.Consequences.Statements
import OurWork.Consequences.Imports

/-!
# Consequences of the theorem on single powers of `t` modulo `m`: proofs

The library's product formula for connected sums and its formula for the mirror image turn the
statements on connected sums into statements on Laurent polynomials.  The crossing bound comes
from the state sum: a state contributes powers of `T` between `-3 n` and `3 n`.
-/

open scoped Manifold
open Polynomial LaurentPolynomial Diagram LinkPoly

universe u

namespace OurWork

/-! ### Congruences between Laurent polynomials -/

/-- The integer `m` divides every coefficient of `f` exactly when `f` is a multiple of `m`. -/
theorem dvd_coeff_iff (m : ℤ) (f : ℤ[T;T⁻¹]) :
    (∀ j, m ∣ f.coeff j) ↔ (m : ℤ[T;T⁻¹]) ∣ f := by
  constructor
  · intro h
    obtain ⟨n, p, hp⟩ := exists_T_pow f
    have hpm : ∀ j, m ∣ p.coeff j := by
      intro j
      have key : ∀ f : ℤ[T;T⁻¹], (f * T n).coeff (j : ℤ) = f.coeff ((j : ℤ) - n) := by
        intro f
        rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
      rw [← coeff_toLaurent_natCast, hp, key]
      exact h _
    obtain ⟨q, rfl⟩ := (C_dvd_iff_dvd_coeff m p).mpr hpm
    refine ⟨toLaurent q * T (-(n : ℤ)), ?_⟩
    have hf : f = toLaurent (Polynomial.C m * q) * T (-(n : ℤ)) := by
      rw [hp, mul_T_assoc]
      simp [T_zero]
    rw [hf, map_mul, mul_assoc]
    simp
  · rintro ⟨g, rfl⟩ j
    have hs : (m : ℤ[T;T⁻¹]) * g = m • g := (zsmul_eq_mul g m).symm
    rw [hs, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

/-- If `V` is `a` modulo `m` and `p` divides `m`, then `V ^ p` is `a ^ p` modulo `m p`. -/
theorem mul_dvd_pow_sub_pow {R : Type*} [CommRing R] {V a : R} {m p : ℕ} (hp : p ∣ m)
    (h : (m : R) ∣ V - a) : ((m * p : ℕ) : R) ∣ V ^ p - a ^ p := by
  have h1 : (p : R) ∣ ∑ i ∈ Finset.range p, V ^ i * a ^ (p - 1 - i) := by
    have hpV : (p : R) ∣ V - a := (Nat.cast_dvd_cast hp).trans h
    have hsum : (∑ i ∈ Finset.range p, V ^ i * a ^ (p - 1 - i)) -
        ∑ i ∈ Finset.range p, a ^ i * a ^ (p - 1 - i) =
        ∑ i ∈ Finset.range p, (V ^ i - a ^ i) * a ^ (p - 1 - i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hconst : ∑ i ∈ Finset.range p, a ^ i * a ^ (p - 1 - i) = p * a ^ (p - 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => a ^ (p - 1)) fun i hi => by
        rw [← pow_add]
        congr 1
        have := Finset.mem_range.mp hi
        omega]
      simp
    have hd : (p : R) ∣ ∑ i ∈ Finset.range p, (V ^ i - a ^ i) * a ^ (p - 1 - i) :=
      Finset.dvd_sum fun i _ => ((hpV.trans (sub_dvd_pow_sub_pow V a i)).mul_right _)
    rw [← hsum, hconst] at hd
    exact (dvd_sub_left (dvd_mul_right _ _)).mp hd
  rw [← geom_sum₂_mul, Nat.cast_mul, mul_comm]
  exact mul_dvd_mul h1 h

/-! ### Connected sums -/

/-- The Jones polynomial of a connected sum of knots is the product. -/
theorem jonesPolynomial_of_isConnectedSum {K₁ K₂ S : Knot3} (h : Knot.IsConnectedSum K₁ K₂ S) :
    S.jonesPolynomial = K₁.jonesPolynomial * K₂.jonesPolynomial := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  have h0 : ∀ j : Fin 1, ¬j ≠ 0 := fun j hj => hj (Subsingleton.elim _ _)
  obtain ⟨P₁, o₁, h₁⟩ := PD.exists_isDiagramOf_link K₁
  obtain ⟨P₂, o₂, h₂⟩ := PD.exists_isDiagramOf_link K₂
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link S
  rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones _ _ _ h₁, Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones _ _ _ h₂,
    Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones _ _ _ hP]
  exact JonesUnknot.jones_eq_mul_of_isConnectedSum ⟨k₁, k₂, k, 0, 0, 0, i₁, i₂, i, hs,
    fun j hj => absurd hj (h0 j), fun j hj => absurd hj (h0 j), fun j hj => absurd hj (h0 j)⟩
    h₁ h₂ hP

/-- The Jones polynomial of an iterated connected sum of `p` copies of `L` is the `p`-th power. -/
theorem jonesPolynomial_of_isIteratedConnectedSum (L : Knot3) :
    ∀ (p : ℕ) (S : Knot3), Knot.IsIteratedConnectedSum (List.replicate p L) S →
      S.jonesPolynomial = L.jonesPolynomial ^ p
  | 0, S, h => by
    rw [pow_zero, ← Knot.Link.JonesPolynomialSanity.jonesPolynomial_unknot]
    exact Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_of_isotopic _ _ h
  | 1, S, h => by
    rw [pow_one]
    exact Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_of_isotopic _ _ h
  | p + 2, S, h => by
    obtain ⟨K', hK', hS⟩ := h
    rw [jonesPolynomial_of_isConnectedSum hS,
      jonesPolynomial_of_isIteratedConnectedSum L (p + 1) K' hK', ← pow_succ']

/-- Proof of `OurWork.jones_connectedSum_mirror`. -/
theorem jones_connectedSum_mirror_proved (L : Knot3) (m : ℕ) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (L.jonesPolynomial - T (2 * k)).coeff j) :
    (∃ S : Knot3, Knot.IsConnectedSum L L.mirror S) ∧
      ∀ S : Knot3, Knot.IsConnectedSum L L.mirror S →
        ∀ j : ℤ, (m : ℤ) ∣ (S.jonesPolynomial - 1).coeff j := by
  refine ⟨Knot.exists_isConnectedSum L L.mirror, fun S hS => (dvd_coeff_iff _ _).mpr ?_⟩
  obtain ⟨g, hg⟩ := (dvd_coeff_iff _ _).mp hV
  have h1 : L.jonesPolynomial = T (2 * k) + (((m : ℕ) : ℤ) : ℤ[T;T⁻¹]) * g := by rw [← hg]; ring
  rw [jonesPolynomial_of_isConnectedSum hS, Knot.Link.JonesPolynomialSanity.jonesPolynomial_mirror, h1]
  have h2 : (T (2 * k) * T (-(2 * k)) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp [T_zero]
  refine ⟨g * T (-(2 * k)) + T (2 * k) * invert g + (((m : ℕ) : ℤ) : ℤ[T;T⁻¹]) * g * invert g, ?_⟩
  rw [map_add, map_mul, invert_T, map_intCast]
  linear_combination h2

/-- Proof of `OurWork.jones_iteratedConnectedSum`. -/
theorem jones_iteratedConnectedSum_proved (L : Knot3) (m p : ℕ) (hp : p ∣ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (L.jonesPolynomial - T (2 * k)).coeff j) :
    (∃ S : Knot3, Knot.IsIteratedConnectedSum (List.replicate p L) S) ∧
      ∀ S : Knot3, Knot.IsIteratedConnectedSum (List.replicate p L) S →
        ∀ j : ℤ, ((m * p : ℕ) : ℤ) ∣ (S.jonesPolynomial - T (2 * (k * p))).coeff j := by
  refine ⟨Knot.exists_isIteratedConnectedSum _, fun S hS => (dvd_coeff_iff _ _).mpr ?_⟩
  have h := (dvd_coeff_iff _ _).mp hV
  rw [Int.cast_natCast] at h ⊢
  have hT : (T (2 * (k * p)) : ℤ[T;T⁻¹]) = T (2 * k) ^ p := by
    rw [T_pow]
    congr 1
    ring
  rw [jonesPolynomial_of_isIteratedConnectedSum L p S hS, hT]
  exact mul_dvd_pow_sub_pow hp h

/-! ### The crossing bound -/

/-- In a code of a knot diagram with `n` crossings, a state with `b` crossings `B`-smoothed has at
most `2 n + 1 - b` circles. -/
theorem numCircles_add_le {D : PD} (h : D.numComponentsB = 1) (s : D.State) :
    D.numCircles s + (Finset.univ.filter fun c => s c = true).card ≤ 2 * D.numCrossings + 1 := by
  have hL := (PD.lipschitz_numCircles D).of_subset (Finset.subset_univ (stateEquiv D s))
  have hs : stateOf D (stateEquiv D s) = s := (stateEquiv D).left_inv s
  rw [hs, stateOf_univ] at hL
  have hd := (PD.isConnected_of_numComponents_eq_one D h).numCircles_add_numCircles_le
  have h1 := PD.one_le_numCircles D (by omega) (fun _ => false)
  have hcard : (stateEquiv D s).card = (Finset.univ.filter fun c => s c = true).card := rfl
  have hle : (stateEquiv D s).card ≤ D.numCrossings := by
    simpa using Finset.card_le_univ (stateEquiv D s)
  have := hL.1
  have := hL.2
  simp only [Finset.card_univ, Fintype.card_fin] at *
  omega

/-- For a diagram of a knot with `n` crossings, `T ^ (3 n) V` is a polynomial in `T` of degree at
most `6 n`. -/
theorem exists_T_pow_mul_jones (D : PD) (o : D.Orientation) (h : D.numComponentsB = 1) :
    ∃ q : ℤ[X], q.natDegree ≤ 6 * D.numCrossings ∧
      (T 1 : ℤ[T;T⁻¹]) ^ (3 * D.numCrossings) * jones D o = toLaurent q := by
  obtain ⟨p, hp⟩ : ∃ p, p = (Finset.univ.filter fun c => D.sign o c = 1).card := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (Finset.univ.filter fun c => D.sign o c = -1).card := ⟨_, rfl⟩
  have hn : p + r = D.numCrossings := by
    have hf : (Finset.univ.filter fun c => D.sign o c = -1) =
        Finset.univ.filter fun c => ¬D.sign o c = 1 := by
      refine Finset.filter_congr fun c _ => ?_
      rcases PD.sign_eq_one_or D o c with h | h <;> rw [h] <;> decide
    rw [hp, hr, hf, Finset.card_filter_add_card_filter_not]
    simp
  let b : D.State → ℕ := fun s => (Finset.univ.filter fun c => s c = true).card
  refine ⟨(-1) ^ D.numCrossings * ∑ s : D.State,
    X ^ (4 * p + r + b s - (D.numCircles s - 1)) * (-X ^ 2 - 1) ^ (D.numCircles s - 1), ?_, ?_⟩
  · have h1 : ((-1 : ℤ[X]) ^ D.numCrossings).natDegree ≤ 0 := by
      rcases neg_one_pow_eq_or ℤ[X] D.numCrossings with h | h <;> rw [h] <;> simp
    refine (natDegree_mul_le.trans (Nat.add_le_add h1 (natDegree_sum_le_of_forall_le _ _
      (n := 6 * D.numCrossings) fun s _ => ?_))).trans (by omega)
    have h2 : (-X ^ 2 - 1 : ℤ[X]).natDegree ≤ 2 := by compute_degree
    have h3 := numCircles_le_of_numComponents_eq_one h s
    have h4 := numCircles_add_le h s
    have h5 : (Finset.univ.filter fun c => s c = true).card ≤ D.numCrossings := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun c => s c = true)
    refine (natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _)
      (natDegree_pow_le_of_le _ h2))).trans ?_
    simp only [b]
    omega
  · have hX : toLaurent (X : ℤ[X]) = (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) :=
      toLaurent_X
    have hT : (T 1 : ℤ[T;T⁻¹]) = (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := rfl
    generalize (isUnit_T (R := ℤ) 1).unit = x at hX hT
    have hcancel : ((x : ℤ[T;T⁻¹])) ^ (2 * r) * ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ (2 * r) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hpow : (x : ℤ[T;T⁻¹]) ^ (3 * D.numCrossings) =
        (x : ℤ[T;T⁻¹]) ^ (3 * p + r) * (x : ℤ[T;T⁻¹]) ^ (2 * r) := by
      rw [← pow_add]
      congr 1
      omega
    have hj : jones D o = (-1) ^ D.numCrossings * (x : ℤ[T;T⁻¹]) ^ p *
        ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ (2 * r) * ∑ s : D.State, (x : ℤ[T;T⁻¹]) ^ b s *
          (-(x : ℤ[T;T⁻¹]) - ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1) := by
      have hx : (isUnit_T (R := ℤ) 1).unit = x := Units.ext hT
      rw [jones, jonesAt, hx, ← hp, ← hr]
    rw [hj, hT, map_mul, map_pow, map_neg, map_one, map_sum]
    have hmain : (x : ℤ[T;T⁻¹]) ^ (3 * p + r) * (x : ℤ[T;T⁻¹]) ^ p * ∑ s : D.State,
        (x : ℤ[T;T⁻¹]) ^ b s *
          (-(x : ℤ[T;T⁻¹]) - ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1) =
        ∑ s : D.State, toLaurent (X ^ (4 * p + r + b s - (D.numCircles s - 1)) *
          (-X ^ 2 - 1) ^ (D.numCircles s - 1) : ℤ[X]) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hk : D.numCircles s - 1 ≤ 4 * p + r + b s := by
        have := numCircles_le_of_numComponents_eq_one h s
        simp only [b]
        omega
      rw [map_mul, map_pow, map_pow, map_sub, map_neg, map_pow, map_one, hX,
        ← pow_mul_loop_pow _ hk, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    rw [← hmain, hpow]
    linear_combination ((-1) ^ D.numCrossings * (x : ℤ[T;T⁻¹]) ^ (3 * p + r) *
      (x : ℤ[T;T⁻¹]) ^ p * ∑ s : D.State, (x : ℤ[T;T⁻¹]) ^ b s *
        (-(x : ℤ[T;T⁻¹]) - ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1)) * hcancel

/-- Proof of `OurWork.natAbs_le_of_coeff_jones_ne_zero`. -/
theorem natAbs_le_of_coeff_jones_ne_zero_proved (P : Diagram.PD) (o : P.Orientation)
    (h : P.numComponentsB = 1) (j : ℤ) (hj : (LinkPoly.jones P o).coeff j ≠ 0) :
    j.natAbs ≤ 3 * P.numCrossings := by
  obtain ⟨q, hq, hV⟩ := exists_T_pow_mul_jones P o h
  have key : ∀ (f : ℤ[T;T⁻¹]) (i n : ℤ), (f * T n).coeff i = f.coeff (i - n) := by
    intro f i n
    rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
  have hc : (toLaurent q).coeff (j + (3 * P.numCrossings : ℕ)) = (LinkPoly.jones P o).coeff j := by
    rw [← hV, T_pow, mul_comm, key]
    congr 1
    push_cast
    ring
  rw [← hc] at hj
  by_contra hlt
  apply hj
  rcases lt_or_ge (j + (3 * P.numCrossings : ℕ)) 0 with h0 | h0
  · rw [coeff_toLaurent]
    simp only [Finsupp.mapDomain]
    rw [← Finsupp.mapDomain, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    have : ((i : ℕ) : ℤ) = j + (3 * P.numCrossings : ℕ) := hi
    omega
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hi, coeff_toLaurent_natCast]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Proof of `OurWork.four_mul_le_numCrossings`. -/
theorem four_mul_le_numCrossings_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (hk : k ≠ 0)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j) :
    4 * m ≤ P.numCrossings := by
  obtain ⟨c, hc⟩ := six_mul_dvd_of_jones_single_power_proved K P o hP m hm k hV
  have hcomp : P.numComponentsB = 1 := by
    obtain ⟨L, -, hL⟩ := hP
    exact hL.numComponents_eq
  have hne : (LinkPoly.jones P o).coeff (2 * k) ≠ 0 := by
    intro h0
    have h := hV (2 * k)
    have hT : (T (2 * k) : ℤ[T;T⁻¹]).coeff (2 * k) = 1 := by
      rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h0, hT, zero_sub, dvd_neg] at h
    have := Int.le_of_dvd one_pos h
    omega
  have hb := natAbs_le_of_coeff_jones_ne_zero_proved P o hcomp (2 * k) hne
  have hc0 : 1 ≤ c.natAbs := by
    rcases Nat.eq_zero_or_pos c.natAbs with h | h
    · rw [Int.natAbs_eq_zero.mp h, mul_zero] at hc
      exact absurd hc hk
    · exact h
  have hkabs : k.natAbs = 6 * m * c.natAbs := by rw [hc, Int.natAbs_mul]; simp [Int.natAbs_mul]
  have h1 : 6 * m ≤ k.natAbs := by rw [hkabs]; exact Nat.le_mul_of_pos_right _ hc0
  omega

/-- Proof of `OurWork.four_mul_le_crossingNumber`. -/
theorem four_mul_le_crossingNumber_proved (L : Knot3) (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (hk : k ≠ 0)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (L.jonesPolynomial - T (2 * k)).coeff j) :
    4 * m ≤ Knot.crossingNumber L := by
  obtain ⟨P, o, hP, hc⟩ := (PD.isLeast_numCrossings_crossingNumber L).1
  rw [← hc]
  rw [Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones _ _ _ hP] at hV
  exact four_mul_le_numCrossings_proved L.toSphere P o ⟨L, Knot.Link.IsotopicB.refl _, hP⟩
    m hm k hk hV

/-! ### The determinant -/

/-- Proof of `OurWork.determinant_of_jones_single_power`: the value of `V` at `t = -1`. -/
theorem determinant_of_jones_single_power_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j)
    (M : Type u) [TopologicalSpace M] (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (m : ℤ) ∣ (orderTorsionH1 M : ℤ) - s := by
  obtain ⟨w, hw, -⟩ := knot_values K P o hP
  have hmod : ∀ j : ℤ, (m : ℤ) ∣ (w - T k).coeff j := by
    intro j
    have h := hV (2 * j)
    rw [← hw, ← subst2_T, ← map_sub, coeff_subst2, if_pos (even_two_mul j)] at h
    have hj : 2 * j / 2 = j := by omega
    rwa [hj] at h
  obtain ⟨g, hg⟩ := (dvd_coeff_iff _ _).mp hmod
  obtain ⟨v, hv⟩ := eval₂_neg_one_int g
  obtain ⟨e, he, hek⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ((-1 : ℂ) ^ k) = e := by
    rcases Int.even_or_odd k with h | h
    · exact ⟨1, Or.inl rfl, by rw [h.neg_one_zpow]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h.neg_one_zpow]; simp⟩
  have hek' : (((-1 : ℂˣ) ^ k : ℂˣ) : ℂ) = e := by rw [← hek]; simp
  have hdet := ((LinkPoly.eval_jones_neg_one_of_knot_proved.{u} K P o hP
    (Units.mk0 Complex.I Complex.I_ne_zero) (by simp)).2.2.2 M p hp).2
  have hI2 : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 2 = (-1 : ℂˣ) := by ext; simp
  have hwg : w = T k + (((m : ℕ) : ℤ) : ℤ[T;T⁻¹]) * g := by rw [← hg]; ring
  have hval : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1) w =
      (((e + m * v : ℤ) : ℝ) : ℂ) := by
    rw [hwg, map_add, map_mul, map_intCast, eval₂_T, hv, hek']
    push_cast
    ring
  rw [← hw, eval₂_subst2, hI2, hval, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs] at hdet
  have hdet' : (orderTorsionH1 M : ℤ) = |e + m * v| := by exact_mod_cast hdet
  rw [hdet']
  rcases abs_choice (e + (m : ℤ) * v) with h | h <;> rw [h]
  · exact ⟨e, he, v, by ring⟩
  · exact ⟨-e, by omega, -v, by ring⟩

/-- Proof of `OurWork.not_three_dvd_determinant`. -/
theorem not_three_dvd_determinant_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (m : ℕ) (h3 : 3 ∣ m) (k : ℤ)
    (hV : ∀ j : ℤ, (m : ℤ) ∣ (LinkPoly.jones P o - T (2 * k)).coeff j)
    (M : Type u) [TopologicalSpace M] (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    ¬ 3 ∣ orderTorsionH1 M := by
  intro hd
  obtain ⟨s, hs, h⟩ := determinant_of_jones_single_power_proved K P o hP m k hV M p hp
  have h3' : (3 : ℤ) ∣ (orderTorsionH1 M : ℤ) - s := (by exact_mod_cast h3 : (3 : ℤ) ∣ m).trans h
  have hd' : (3 : ℤ) ∣ (orderTorsionH1 M : ℤ) := by exact_mod_cast hd
  generalize (orderTorsionH1 M : ℤ) = N at h3' hd'
  omega

/-! ### Point 4 of Theorem 6.5 -/

/-- Proof of `OurWork.isLeast_three_pow`. -/
theorem isLeast_three_pow_proved :
    ∀ c ∈ ([(2, 1), (4, 2), (5, 2), (7, 3), (8, 4), (10, 4)] : List (ℕ × ℕ)),
      IsLeast {j : ℕ | 1 ≤ j ∧
        (2 * (c.1 : ℤ) ∣ 3 ^ j - 1 ∨ 2 * (c.1 : ℤ) ∣ 3 ^ j + 1)} c.2 := by
  have key : ∀ c ∈ ([(2, 1), (4, 2), (5, 2), (7, 3), (8, 4), (10, 4)] : List (ℕ × ℕ)),
      (1 ≤ c.2 ∧ (2 * (c.1 : ℤ) ∣ 3 ^ c.2 - 1 ∨ 2 * (c.1 : ℤ) ∣ 3 ^ c.2 + 1)) ∧
        ∀ j < c.2, ¬(1 ≤ j ∧ (2 * (c.1 : ℤ) ∣ 3 ^ j - 1 ∨ 2 * (c.1 : ℤ) ∣ 3 ^ j + 1)) := by
    decide
  exact fun c hc => ⟨(key c hc).1, fun j hj => not_lt.mp fun hlt => (key c hc).2 j hlt hj⟩

/-- Proof of `OurWork.dimH1Mod3_eq_zero_or_le`. -/
theorem dimH1Mod3_eq_zero_or_le_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (c : ℕ × ℕ) (hc : c ∈ [(2, 1), (4, 2), (5, 2), (7, 3), (8, 4), (10, 4)])
    (hV : ∀ j : ℤ, (c.1 : ℤ) ∣ (LinkPoly.jones P o - 1).coeff j)
    (M : Type u) [TopologicalSpace M] (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    dimH1Mod3 M = 0 ∨ 2 * c.2 ≤ dimH1Mod3 M := by
  have hm : 2 ≤ c.1 := by
    have : ∀ c ∈ ([(2, 1), (4, 2), (5, 2), (7, 3), (8, 4), (10, 4)] : List (ℕ × ℕ)), 2 ≤ c.1 := by
      decide
    exact this c hc
  obtain ⟨⟨ε, j, hε, hd, -, hdiv⟩, -⟩ :=
    (jones_sixthRoot_of_modEq_proved.{u} K P o hP c.1 hm hV).2 M p hp
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · exact Or.inl (by rw [hd, h0])
  · refine Or.inr ?_
    rw [hd]
    refine Nat.mul_le_mul_left 2 ((isLeast_three_pow_proved c hc).2 ⟨h0, ?_⟩)
    rcases hε with h | h
    · exact Or.inl (by simpa [h] using hdiv)
    · refine Or.inr ?_
      obtain ⟨x, hx⟩ := hdiv
      rw [h] at hx
      exact ⟨-x, by linear_combination -hx⟩

end OurWork
