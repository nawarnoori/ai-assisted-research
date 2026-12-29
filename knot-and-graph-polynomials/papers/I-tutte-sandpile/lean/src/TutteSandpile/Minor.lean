import TutteSandpile.Linear
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# The matrix-tree theorem for principal minors

`det_redLap`: the determinant of the Laplacian without the rows and columns in `Z` is the weighted
number of forests in which every component contains exactly one vertex of `Z`.
-/

open Finset

namespace TutteSandpile

variable {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
variable {ends : E → Sym2 V} {s t : E → V} (hst : ∀ e, ends e = s(s e, t e))
include hst

omit [Fintype V] [Fintype E] [DecidableEq E] hst in
theorem off_diag (x : R) {a b u v : V} (h : u ≠ v) :
    -(if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then x else 0) =
      x * ((if u = a then 1 else 0) - (if u = b then 1 else 0)) *
        ((if v = a then 1 else 0) - (if v = b then 1 else 0)) := by
  simp only [show ∀ x y : V, (if x = y then (1 : R) else 0) = if y = x then 1 else 0 from
    fun x y => by simp only [eq_comm]]
  by_cases h1 : a = u
  · subst h1
    by_cases h2 : b = a
    · subst h2; simp [h]
    · by_cases h3 : b = v <;> simp [h, h.symm, h2, h3]
  · by_cases h2 : b = u
    · subst h2
      by_cases h3 : a = v
      · subst h3; simp [h, h1]
      · simp [h, h1, h3]
    · simp [h1, h2]

omit [Fintype V] [DecidableEq E] in
/-- The Laplacian is the sum of the products of the edge vectors with themselves. -/
theorem lap_apply (w : E → R) (u v : V) :
    lap ends w u v = ∑ e, w e * d R s t e u * d R s t e v := by
  classical
  rw [lap, Matrix.of_apply]
  split_ifs with h
  · subst h
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    rw [hst e]
    simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff, d]
    by_cases h1 : u = s e <;> by_cases h2 : u = t e
    · simp [← h1, ← h2]
    · have : s e ≠ t e := fun h => h2 (h1.trans h)
      simp [h1, this]
    · have : s e ≠ t e := fun h => h1 (h2.trans h.symm)
      simp [h2, this, this.symm]
    · simp [h1, h2]
  · rw [sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [hst e]
    simp only [Sym2.eq_iff, d]
    exact off_diag (w e) h

/-- Every component of `A` contains a vertex of `Z`. -/
def Covers (ends : E → Sym2 V) (A : Finset E) (Z : Finset V) : Prop :=
  ∀ v, ∃ z ∈ Z, conn ends A v z

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype E] [DecidableEq E] in
theorem det_ne_zero_iff_covers (k : Type*) [Field k] {A : Finset E} {Z : Finset V} (i : ι ≃ {v // v ∉ Z})
    (g : ι ≃ A) : (Matrix.of fun a b => d k s t (g b).1 (i a).1).det ≠ 0 ↔ Covers ends A Z := by
  classical
  rw [ne_eq, ← Matrix.exists_vecMul_eq_zero_iff, not_exists]
  have key : ∀ (h : V → k), (∀ z ∈ Z, h z = 0) → ∀ b,
      Matrix.vecMul (fun a => h (i a).1) (Matrix.of fun a b => d k s t (g b).1 (i a).1) b =
        h (s (g b).1) - h (t (g b).1) := by
    intro h hz b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
    rw [Equiv.sum_comp i (fun v : {v // v ∉ Z} => h v.1 * d k s t (g b).1 v.1)]
    have h1 : ∑ v, h v * d k s t (g b).1 v = h (s (g b).1) - h (t (g b).1) := by
      simp [d, mul_sub, sum_sub_distrib]
    rw [← h1, ← sum_subtype (univ.filter (· ∉ Z)) (by simp) (fun v => h v * d k s t (g b).1 v),
      sum_filter_of_ne]
    intro v _ hv hvZ
    exact hv (by rw [hz v hvZ, zero_mul])
  constructor
  · intro H v
    by_contra hv
    simp only [not_exists, not_and] at hv
    let h : V → k := fun u => if conn ends A v u then 1 else 0
    have hz : ∀ z ∈ Z, h z = 0 := fun z hz => by simp [h, hv z hz]
    have hvZ : v ∉ Z := fun h1 => hv v h1 ((conn ends A).refl v)
    refine H (fun a => h (i a).1) ⟨fun h0 => ?_, ?_⟩
    · have := congrFun h0 (i.symm ⟨v, hvZ⟩)
      simp [h] at this
    · ext b
      rw [key h hz b]
      have h1 := conn_edge hst (g b).2
      have h2 : conn ends A v (s (g b).1) ↔ conn ends A v (t (g b).1) :=
        ⟨fun h => (conn ends A).trans h h1, fun h => (conn ends A).trans h ((conn ends A).symm h1)⟩
      simp [h, h2]
  · rintro hc y ⟨hy, h0⟩
    apply hy
    let h : V → k := fun u => if hu : u ∉ Z then y (i.symm ⟨u, hu⟩) else 0
    have hz : ∀ z ∈ Z, h z = 0 := fun z hz => by simp [h, hz]
    have hyh : y = fun a => h (i a).1 := by
      ext a; simp [h, (i a).2]
    ext a
    have hconst : ∀ e ∈ A, h (s e) = h (t e) := by
      intro e he
      have := key h hz (g.symm ⟨e, he⟩)
      rw [← hyh, h0] at this
      simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact sub_eq_zero.1 this.symm
    obtain ⟨z, hzZ, hcz⟩ := hc (i a).1
    rw [hyh]
    exact (const_of_conn hst hconst hcz).trans (hz z hzZ)

omit [Fintype V] hst in
theorem det_ne_zero_iff_good {A : Finset E} {Z : Finset V} (i : ι ≃ {v // v ∉ Z})
    (g : ι ≃ A) : (Matrix.of fun a b => d ℚ s t (g b).1 (i a).1).det ≠ 0 ↔ Good s t A Z := by
  classical
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff, not_exists]
  have key : ∀ (x : E → ℚ), (∀ e ∉ A, x e = 0) → ∀ a,
      Matrix.mulVec (Matrix.of fun a b => d ℚ s t (g b).1 (i a).1) (fun b => x (g b).1) a =
        bd ℚ s t x (i a).1 := by
    intro x hx a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, bd]
    rw [Equiv.sum_comp g (fun e : A => d ℚ s t e.1 (i a).1 * x e.1),
      ← sum_subset (subset_univ A) (fun e _ he => by simp [hx e he]), ← sum_coe_sort A]
    exact sum_congr rfl fun e _ => mul_comm _ _
  constructor
  · intro H x hx hv
    by_contra hne
    refine H (fun b => x (g b).1) ⟨fun h0 => hne ?_, ?_⟩
    · ext e
      by_cases he : e ∈ A
      · simpa using congrFun h0 (g.symm ⟨e, he⟩)
      · exact hx e he
    · ext a
      rw [key x hx]; exact hv _ (i a).2
  · rintro H y ⟨hy, h0⟩
    apply hy
    let x : E → ℚ := fun e => if he : e ∈ A then y (g.symm ⟨e, he⟩) else 0
    have hx : ∀ e ∉ A, x e = 0 := fun e he => by simp [x, he]
    have hyx : y = fun b => x (g b).1 := by ext b; simp [x]
    have := H x hx fun v hv => by
      have h1 := key x hx (i.symm ⟨v, hv⟩)
      rw [← hyx, h0] at h1
      simpa using h1.symm
    rw [hyx, this]; rfl

open Classical in
/-- The square of the determinant of the edge vectors is 1 for a rooted forest and 0 otherwise. The
reason is that whether the determinant vanishes in a field does not depend on the field. -/
theorem det_sq {A : Finset E} {Z : Finset V} (i : ι ≃ {v // v ∉ Z}) (g : ι ≃ A) :
    (Matrix.of fun a b => d R s t (g b).1 (i a).1).det ^ 2 = if Good s t A Z then 1 else 0 := by
  let D : ℤ := (Matrix.of fun a b => d ℤ s t (g b).1 (i a).1).det
  have hR : (Matrix.of fun a b => d R s t (g b).1 (i a).1).det = (D : R) := by
    have := (Int.castRingHom R).map_det (Matrix.of fun a b => d ℤ s t (g b).1 (i a).1)
    rw [eq_intCast] at this
    rw [this]; congr 1; ext a b
    simp [d]
  have hmap : ∀ (S : Type) [CommRing S], (Matrix.of fun a b => d S s t (g b).1 (i a).1).det = (D : S) := by
    intro S _
    have := (Int.castRingHom S).map_det (Matrix.of fun a b => d ℤ s t (g b).1 (i a).1)
    rw [eq_intCast] at this
    rw [this]; congr 1; ext a b
    simp [d]
  have hQ : D ≠ 0 ↔ Good s t A Z := by
    rw [← det_ne_zero_iff_good i g, hmap]; simp
  have hc : ∀ (k : Type) [Field k], (D : k) ≠ 0 ↔ D ≠ 0 := by
    intro k _
    rw [← hmap k, det_ne_zero_iff_covers hst k i g, ← det_ne_zero_iff_covers hst ℚ i g, hmap ℚ]; simp
  have hD : D ≠ 0 → D.natAbs = 1 := by
    intro h0
    by_contra h1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    have : Fact p.Prime := ⟨hp⟩
    exact (hc (ZMod p)).2 h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).2 (Int.natCast_dvd.2 hpd))
  rw [hR]
  split_ifs with h
  · have := hD (hQ.2 h)
    rcases Int.natAbs_eq_iff.1 this with h | h <;> simp [h]
  · have : D = 0 := by by_contra h1; exact h (hQ.1 h1)
    simp [this]

omit hst in
open Classical in
/-- The weighted number of forests without two vertices of `Z` in one component and with `c`
components that contain no vertex of `Z`. -/
noncomputable def forests (s t : E → V) (w : E → R) (Z : Finset V) (c : ℕ) : R :=
  ∑ A : Finset E with Good s t A Z ∧ #A + #Z + c = Fintype.card V, ∏ e ∈ A, w e

theorem det_redLap (w : E → R) (Z : Finset V) : (redLap ends w Z).det = forests s t w Z 0 := by
  classical
  let p := Fintype.card {v // v ∉ Z}
  have hp : p + #Z = Fintype.card V := by
    have := Fintype.card_subtype_compl (fun v => v ∈ Z)
    simp only [Fintype.card_coe] at this
    have h2 := card_le_univ Z
    omega
  let i : Fin p ≃ {v // v ∉ Z} := (Fintype.equivFin _).symm
  let _ : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have h1 : (redLap ends w Z).submatrix i i =
      Matrix.of (fun a e => w e * d R s t e (i a).1) * (Matrix.of fun a e => d R s t e (i a).1).transpose := by
    ext a b
    simp [redLap, lap_apply hst, Matrix.mul_apply]
  rw [← Matrix.det_submatrix_equiv_self i, h1]
  rw [TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  have key : ∀ σ : Set.powersetCard E p,
      TauCeti.plucker (fun a e => w e * d R s t e (i a).1) σ *
        TauCeti.plucker (fun a e => d R s t e (i a).1) σ =
      if Good s t σ.1 Z then ∏ e ∈ σ.1, w e else 0 := by
    intro σ
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply]
    set em := Set.powersetCard.ofFinEmbEquiv.symm σ with hem
    have hr : ∀ e, e ∈ σ.1 ↔ ∃ j, em j = e := fun e =>
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem σ e).symm
    let g : Fin p ≃ σ.1 := Equiv.ofBijective (fun j => ⟨em j, (hr _).2 ⟨j, rfl⟩⟩)
      ⟨fun a b hab => em.injective (congrArg Subtype.val hab), fun e => by
        obtain ⟨j, hj⟩ := (hr e.1).1 e.2
        exact ⟨j, Subtype.ext hj⟩⟩
    have h2 := Matrix.det_mul_row (fun j => w (em j)) (Matrix.of fun a b => d R s t (em b) (i a).1)
    simp only [Matrix.of_apply] at h2
    rw [h2, mul_assoc, ← sq]
    have h3 := det_sq (R := R) hst (Z := Z) i g
    change (Matrix.of fun a b => d R s t (em b) (i a).1).det ^ 2 = _ at h3
    rw [h3, mul_ite, mul_one, mul_zero]
    congr 1
    rw [← prod_coe_sort σ.1 w, ← Equiv.prod_comp g]
    rfl
  rw [sum_congr rfl fun σ _ => key σ, forests,
    ← sum_subtype (univ.filter fun A : Finset E => #A = p) (by simp)
      (fun A => if Good s t A Z then ∏ e ∈ A, w e else 0), ← sum_filter, filter_filter]
  refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
  rw [and_comm]
  exact and_congr_right fun _ => by omega

end TutteSandpile
