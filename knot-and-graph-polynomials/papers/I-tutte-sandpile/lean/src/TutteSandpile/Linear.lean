import TutteSandpile.Defs

/-!
# Forests as independent sets of vectors

An edge from `s e` to `t e` gives the vector `δ(s e) - δ(t e)`. The relation between connectedness and
linear independence of these vectors replaces all arguments about paths and cycles.
-/

open Finset

namespace TutteSandpile

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (k : Type*) [Field k]

/-- The vector of an edge. -/
def d (R : Type*) [Ring R] (s t : E → V) (e : E) (v : V) : R :=
  (if v = s e then 1 else 0) - (if v = t e then 1 else 0)

variable {ends : E → Sym2 V} {s t : E → V} (hst : ∀ e, ends e = s(s e, t e))
include hst

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem conn_edge {A : Finset E} {e : E} (he : e ∈ A) : conn ends A (s e) (t e) :=
  Relation.EqvGen.rel _ _ ⟨e, he, hst e⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A function that takes the same value at both ends of every edge of `A` is constant on components. -/
theorem const_of_conn {α : Type*} {A : Finset E} {h : V → α} (hh : ∀ e ∈ A, h (s e) = h (t e)) {a b : V}
    (hab : conn ends A a b) : h a = h b := by
  change Relation.EqvGen _ a b at hab
  induction hab with
  | rel x y hxy =>
    obtain ⟨e, he, h1⟩ := hxy
    rw [hst e, Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hh e he
    · exact (hh e he).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h1 h2 => exact h1.trans h2

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] hst in
theorem conn_mono {A B : Finset E} (h : A ⊆ B) {a b : V} (hab : conn ends A a b) : conn ends B a b :=
  Relation.EqvGen.mono (r := fun u v => ∃ e ∈ A, ends e = s(u, v)) (p := fun u v => ∃ e ∈ B, ends e = s(u, v))
    (fun _ _ ⟨e, he, h1⟩ => ⟨e, h he, h1⟩) a b hab

omit hst in
/-- The sum of the edge vectors with coefficients `x`. -/
def bd (s t : E → V) (x : E → k) (v : V) : k := ∑ e, x e * d k s t e v

omit [DecidableEq E] hst in
theorem sum_mul_bd (h : V → k) (x : E → k) :
    ∑ v, h v * bd k s t x v = ∑ e, x e * (h (s e) - h (t e)) := by
  simp only [bd, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [d, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

omit hst [Fintype V] [DecidableEq E] in
theorem bd_add (x y : E → k) (v : V) : bd k s t (x + y) v = bd k s t x v + bd k s t y v := by
  simp [bd, add_mul, sum_add_distrib]

omit hst [Fintype V] [DecidableEq E] in
theorem bd_smul (c : k) (x : E → k) (v : V) : bd k s t (c • x) v = c * bd k s t x v := by
  simp [bd, mul_sum, mul_assoc]

omit hst [Fintype V] in
theorem bd_single (e : E) (c : k) (v : V) : bd k s t (Pi.single e c) v = c * d k s t e v := by
  simp [bd, Pi.single_apply, ite_mul]

omit [Fintype V] in
/-- A path from `a` to `b` in `A` gives coefficients on `A` whose sum of edge vectors is `δ(a) - δ(b)`. -/
theorem exists_path {A : Finset E} {a b : V} (hab : conn ends A a b) :
    ∃ x : E → k, (∀ e ∉ A, x e = 0) ∧
      ∀ v, bd k s t x v = (if v = a then 1 else 0) - (if v = b then 1 else 0) := by
  change Relation.EqvGen _ a b at hab
  induction hab with
  | rel x y hxy =>
    obtain ⟨e, he, h1⟩ := hxy
    rw [hst e, Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Pi.single e 1, fun f hf => Pi.single_eq_of_ne (by rintro rfl; exact hf he) _, fun v => ?_⟩
      simp [bd_single, d]
    · refine ⟨Pi.single e (-1), fun f hf => Pi.single_eq_of_ne (by rintro rfl; exact hf he) _, fun v => ?_⟩
      simp [bd_single, d]
  | refl x => exact ⟨0, fun _ _ => rfl, fun v => by simp [bd]⟩
  | symm x y _ ih =>
    obtain ⟨x, h1, h2⟩ := ih
    refine ⟨(-1 : k) • x, fun e he => by simp [h1 e he], fun v => ?_⟩
    rw [bd_smul, h2]; ring
  | trans x y z _ _ h1 h2 =>
    obtain ⟨x1, h1, h1'⟩ := h1
    obtain ⟨x2, h2, h2'⟩ := h2
    refine ⟨x1 + x2, fun e he => by simp [h1 e he, h2 e he], fun v => ?_⟩
    rw [bd_add, h1', h2']; ring

omit hst in
/-- The edge vectors of `A`, restricted to the vertices outside `Z`, are linearly independent over `ℚ`.
It means that `A` is a forest and that no component contains two vertices of `Z`. -/
def Good (s t : E → V) (A : Finset E) (Z : Finset V) : Prop :=
  ∀ x : E → ℚ, (∀ e ∉ A, x e = 0) → (∀ v ∉ Z, bd ℚ s t x v = 0) → x = 0

omit hst in
/-- The component of `v` contains no vertex of `Z`. -/
def Free (ends : E → Sym2 V) (A : Finset E) (Z : Finset V) (v : V) : Prop :=
  ∀ z ∈ Z, ¬ conn ends A v z

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem free_ends {A : Finset E} {Z : Finset V} {e : E} (he : e ∈ A) :
    Free ends A Z (s e) ↔ Free ends A Z (t e) := by
  have := conn_edge hst he
  exact ⟨fun h z hz h1 => h z hz ((conn ends A).trans this h1),
    fun h z hz h1 => h z hz ((conn ends A).trans ((conn ends A).symm this) h1)⟩

omit [DecidableEq E] in
/-- The coefficients of a combination of edge vectors add up to 0 on every component. -/
theorem sum_comp {A : Finset E} {x : E → ℚ} (hx : ∀ e ∉ A, x e = 0) (u : V) [DecidablePred (conn ends A u)] :
    ∑ v with conn ends A u v, bd ℚ s t x v = 0 := by
  have h := sum_mul_bd ℚ (s := s) (t := t) (fun v => if conn ends A u v then (1 : ℚ) else 0) x
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter] at h
  rw [h]
  refine sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ A
  · have := conn_edge hst he
    have h2 : conn ends A u (s e) ↔ conn ends A u (t e) :=
      ⟨fun h => (conn ends A).trans h this, fun h => (conn ends A).trans h ((conn ends A).symm this)⟩
    simp [h2]
  · simp [hx e he]

/-- A new root may be added exactly in a component without a root. -/
theorem good_insert {A : Finset E} {Z : Finset V} {u : V} (hu : u ∉ Z) :
    Good s t A (insert u Z) ↔ Good s t A Z ∧ Free ends A Z u := by
  classical
  constructor
  · intro h
    refine ⟨fun x hx hv => h x hx fun v hvZ => hv v fun h1 => hvZ (mem_insert_of_mem h1), ?_⟩
    intro z hz hc
    obtain ⟨x, hx, hb⟩ := exists_path ℚ hst hc
    have h0 := h x hx fun v hv => by
      rw [hb, ite_eq_right (by rintro rfl; simp at hv), ite_eq_right (by rintro rfl; simp [hz] at hv)]; simp
    have := hb u
    rw [h0, ite_eq_left rfl, ite_eq_right (by rintro rfl; exact hu hz)] at this
    simp [bd] at this
  · rintro ⟨h, hf⟩ x hx hv
    refine h x hx fun v hvZ => ?_
    by_cases hvu : v = u
    · subst hvu
      have h1 := sum_comp hst hx v
      rwa [sum_eq_single_of_mem v (by simp)] at h1
      intro b hb hbv
      refine hv b ?_
      simp only [mem_filter, mem_univ, true_and] at hb
      simp only [mem_insert, not_or]
      exact ⟨hbv, fun hbZ => hf b hbZ hb⟩
    · exact hv v (by simp [hvu, hvZ])

/-- An edge may be exchanged for its two ends as new roots exactly in a component without a root. -/
theorem good_edge {A : Finset E} {Z : Finset V} {e : E} (he : e ∉ A) (hne : s e ≠ t e)
    (hs : s e ∉ Z) (ht : t e ∉ Z) :
    Good s t A (Z ∪ {s e, t e}) ↔ Good s t (insert e A) Z ∧ Free ends (insert e A) Z (s e) := by
  classical
  have key : ∀ x : E → ℚ, (∀ f ∉ insert e A, x f = 0) →
      ∃ y : E → ℚ, (∀ f ∉ A, y f = 0) ∧ x = y + Pi.single e (x e) := by
    intro x hx
    refine ⟨x - Pi.single e (x e), fun f hf => ?_, by simp⟩
    by_cases hfe : f = e
    · subst hfe; simp
    · simp [hfe, hx f (by simp [hfe, hf])]
  constructor
  · intro h
    have main : ∀ x : E → ℚ, (∀ f ∉ insert e A, x f = 0) →
        (∀ v ∉ Z ∪ {s e, t e}, bd ℚ s t x v = 0) → x = Pi.single e (x e) := by
      intro x hx hv
      obtain ⟨y, hy, hxy⟩ := key x hx
      have : y = 0 := h y hy fun v hv' => by
        have h1 := hv v hv'
        rw [hxy, bd_add, bd_single] at h1
        simp only [mem_union, mem_insert, mem_singleton, not_or] at hv'
        simpa [d, hv'.2.1, hv'.2.2] using h1
      simpa [this] using hxy
    refine ⟨fun x hx hv => ?_, fun z hz hc => ?_⟩
    · have h1 := main x hx fun v hv' => hv v fun h2 => hv' (mem_union_left _ h2)
      have h2 := hv (s e) hs
      rw [h1, bd_single] at h2
      simp [d, hne] at h2
      rw [h1, h2]; simp
    · obtain ⟨x, hx, hb⟩ := exists_path ℚ hst hc
      have h1 := main x hx fun v hv' => by
        simp only [mem_union, mem_insert, mem_singleton, not_or] at hv'
        rw [hb, ite_eq_right hv'.2.1, ite_eq_right (by rintro rfl; exact hv'.1 hz)]; simp
      have h2 := hb z
      have hz1 : z ≠ s e := by rintro rfl; exact hs hz
      have hz2 : z ≠ t e := by rintro rfl; exact ht hz
      rw [h1, bd_single] at h2
      simp [d, hz1, hz2] at h2
  · rintro ⟨h, hf⟩ x hx hv
    have hx' : ∀ f ∉ insert e A, x f = 0 := fun f hf => hx f fun h1 => hf (mem_insert_of_mem h1)
    have h1 := sum_comp hst hx' (s e)
    have hcon : conn ends (insert e A) (s e) (t e) := conn_edge hst (mem_insert_self _ _)
    rw [← sum_subset (s₁ := {s e, t e}), sum_pair hne] at h1
    rotate_left
    · intro v hv'
      simp only [mem_insert, mem_singleton] at hv'
      rcases hv' with rfl | rfl
      · simp
      · simpa using hcon
    · intro v hv' hv2
      simp only [mem_filter, mem_univ, true_and] at hv'
      exact hv v (by simp only [mem_union, not_or]; exact ⟨fun hz => hf v hz hv', hv2⟩)
    have h2 := h (x + Pi.single e (-(bd ℚ s t x (s e)))) (fun f hf => by
        have : f ≠ e := by rintro rfl; simp at hf
        simp [this, hx' f hf]) (fun v hvZ => by
        rw [bd_add, bd_single]
        by_cases h3 : v = s e
        · subst h3; simp [d, hne]
        by_cases h4 : v = t e
        · subst h4; simp [d, hne.symm]; linarith
        rw [hv v (by simp [hvZ, h3, h4])]; simp [d, h3, h4])
    have h3 := congrFun h2 e
    simp [hx e he] at h3
    rw [h3] at h2
    simpa using h2

omit [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E] hst in
theorem free_symm_nonmem {A : Finset E} {Z : Finset V} {v : V} (h : Free ends A Z v) : v ∉ Z :=
  fun hv => h v hv ((conn ends A).refl v)

open Classical in
/-- The components without a root have together `c` more vertices than edges. -/
theorem card_free {A : Finset E} {Z : Finset V} (h : Good s t A Z) {c : ℕ}
    (hc : #A + #Z + c = Fintype.card V) :
    #{v | Free ends A Z v} = #{e ∈ A | Free ends A Z (s e)} + c := by
  let P := {v : V // v ∉ Z ∧ ¬ Free ends A Z v}
  let Q := {e : E // e ∈ A ∧ ¬ Free ends A Z (s e)}
  -- extension by zero
  let ex : (Q → ℚ) → E → ℚ := fun x e => if he : e ∈ A ∧ ¬ Free ends A Z (s e) then x ⟨e, he⟩ else 0
  let ey : (P → ℚ) → V → ℚ := fun y v => if hv : v ∉ Z ∧ ¬ Free ends A Z v then y ⟨v, hv⟩ else 0
  let f : (Q → ℚ) →ₗ[ℚ] (P → ℚ) :=
    { toFun := fun x v => bd ℚ s t (ex x) v
      map_add' := fun x y => by
        ext v
        rw [Pi.add_apply, ← bd_add]; congr 1; ext e
        simp only [ex, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r x => by
        ext v
        rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← bd_smul]; congr 1; ext e
        simp only [ex, Pi.smul_apply]; split_ifs <;> simp }
  have ea : ∀ (x y : P → ℚ) v, ey (x + y) v = ey x v + ey y v := fun x y v => by
    simp only [ey, Pi.add_apply]; split_ifs <;> simp
  have es : ∀ (r : ℚ) (x : P → ℚ) v, ey (r • x) v = r * ey x v := fun r x v => by
    simp only [ey, Pi.smul_apply]; split_ifs <;> simp
  let g : (P → ℚ) →ₗ[ℚ] (Q → ℚ) :=
    { toFun := fun y e => ey y (s e) - ey y (t e)
      map_add' := fun x y => by
        ext v
        simp only [ea, Pi.add_apply]; ring
      map_smul' := fun r x => by
        ext v
        simp only [es, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ex x = 0 := by
      refine h _ (fun e he => by simp [ex, he]) fun v hv => ?_
      by_cases hvf : Free ends A Z v
      · refine sum_eq_zero fun e _ => ?_
        by_cases he : e ∈ A ∧ ¬ Free ends A Z (s e)
        · have h1 : v ≠ s e := by rintro rfl; exact he.2 hvf
          have h2 : v ≠ t e := by rintro rfl; exact he.2 ((free_ends hst he.1).2 hvf)
          simp [d, h1, h2]
        · simp [ex, he]
      · exact congrFun hx ⟨v, hv, hvf⟩
    ext e
    have := congrFun h0 e.1
    simpa [ex, e.2.1, e.2.2] using this
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hc : ∀ e ∈ A, ey y (s e) = ey y (t e) := by
      intro e he
      by_cases hfr : Free ends A Z (s e)
      · have h2 := (free_ends hst he).1 hfr
        simp [ey, hfr, h2]
      · exact sub_eq_zero.1 (congrFun hy ⟨e, he, hfr⟩)
    ext v
    have hv := v.2.2
    simp only [Free, not_forall, not_not] at hv
    obtain ⟨z, hz, hvz⟩ := hv
    have := const_of_conn hst hc hvz
    simpa [ey, v.2.1, v.2.2, hz] using this
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_le_finrank_of_injective hg
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  have hP : Fintype.card P = #{v | v ∉ Z ∧ ¬ Free ends A Z v} := Fintype.card_subtype _
  have hQ : Fintype.card Q = #{e ∈ A | ¬ Free ends A Z (s e)} := by
    rw [Fintype.card_subtype]; congr 1; ext e; simp
  have h3 := card_filter_add_card_filter_not (s := A) (fun e => Free ends A Z (s e))
  have h4 : #{v | Free ends A Z v} + #{v | v ∉ Z ∧ ¬ Free ends A Z v} + #Z = Fintype.card V := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← card_univ]
    · congr 1; ext v; simp; tauto
    · rw [disjoint_left]; intro v hv hvZ
      simp only [mem_union, mem_filter, mem_univ, true_and] at hv
      rcases hv with hv | hv
      · exact free_symm_nonmem hv hvZ
      · exact hv.1 hvZ
    · rw [disjoint_left]; intro v; simp; tauto
  omega

/-- A set of edges is independent exactly if it is a forest: edges plus components is vertices. -/
theorem good_empty_iff (A : Finset E) : Good s t A ∅ ↔ #A + comps ends A = Fintype.card V := by
  classical
  let M : Matrix V A ℚ := Matrix.of fun v e => d ℚ s t e.1 v
  have h1 : Good s t A ∅ ↔ M.rank = #A := by
    have : M.rank + Module.finrank ℚ (LinearMap.ker M.mulVecLin) = #A := by
      have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      simpa [Matrix.rank] using this
    have h2 : Good s t A ∅ ↔ LinearMap.ker M.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      have hbd : ∀ (x : E → ℚ), (∀ e ∉ A, x e = 0) → ∀ v, bd ℚ s t x v = M.mulVec (fun e => x e.1) v := by
        intro x hx v
        simp only [bd, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
        rw [← sum_subset (subset_univ A) (fun e _ he => by simp [hx e he]), ← sum_coe_sort A]
        exact sum_congr rfl fun e _ => mul_comm _ _
      constructor
      · intro h y hy
        have h0 := h (fun e => if he : e ∈ A then y ⟨e, he⟩ else 0) (fun e he => by simp [he]) (fun v _ => by
          rw [hbd _ (fun e he => by simp [he])]
          simpa using congrFun hy v)
        ext e
        simpa using congrFun h0 e.1
      · intro h x hx hv
        have h0 := h (fun e => x e.1) (by ext v; rw [Matrix.mulVecLin_apply, ← hbd x hx]; exact hv v (by simp))
        ext e
        by_cases he : e ∈ A
        · exact congrFun h0 ⟨e, he⟩
        · exact hx e he
    rw [h2, ← Submodule.finrank_eq_zero]
    omega
  have h3 : M.rank + comps ends A = Fintype.card V := by
    rw [← Matrix.rank_transpose]
    have h4 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h4
    rw [Matrix.rank, ← h4]
    congr 1
    have hv : ∀ h : V → ℚ, h ∈ LinearMap.ker M.transpose.mulVecLin ↔ ∀ e ∈ A, h (s e) = h (t e) := by
      intro h
      rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
      refine forall₂_congr fun e he => ?_
      have : M.transpose.mulVecLin h ⟨e, he⟩ = h (s e) - h (t e) := by
        simp [Matrix.mulVec, dotProduct, M, d, sub_mul]
      rw [this]; simp [sub_eq_zero]
    let φ : (Quotient (conn ends A) → ℚ) ≃ₗ[ℚ] LinearMap.ker M.transpose.mulVecLin :=
      { toFun := fun h => ⟨fun v => h ⟦v⟧, (hv _).2 fun e he => congrArg h (Quotient.sound (conn_edge hst he))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun h => Quotient.lift h.1 fun a b hab => const_of_conn hst ((hv _).1 h.2) hab
        left_inv := fun h => by ext q; induction q using Quotient.ind; rfl
        right_inv := fun h => rfl }
    have : Fintype (Quotient (conn ends A)) := Fintype.ofFinite _
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, comps, Nat.card_eq_fintype_card]
  rw [h1]; omega

omit [DecidableEq E] in
/-- For a root set of the whole graph the roots do not matter. -/
theorem good_rootSet_iff {Z : Finset V} (hZ : IsRootSet ends Z) (A : Finset E) :
    Good s t A Z ↔ Good s t A ∅ := by
  classical
  refine ⟨fun h x hx hv => h x hx fun v _ => hv v (by simp), fun h x hx hv => h x hx fun v _ => ?_⟩
  by_cases hvZ : v ∈ Z
  · have h1 := sum_comp hst (A := univ) (x := x) (by simp) v
    rwa [sum_eq_single_of_mem v (by simp)] at h1
    intro b hb hbv
    refine hv b fun hbZ => hbv ?_
    simp only [mem_filter, mem_univ, true_and] at hb
    exact (hZ v).unique ⟨hbZ, hb⟩ ⟨hvZ, (conn ends univ).refl v⟩
  · exact hv v hvZ

omit [Fintype V] [DecidableEq V] [DecidableEq E] hst in
theorem card_rootSet {Z : Finset V} (hZ : IsRootSet ends Z) : #Z = comps ends univ := by
  have h : Function.Bijective fun z : Z => (Quotient.mk (conn ends univ) z.1) := by
    constructor
    · intro a b hab
      exact Subtype.ext ((hZ a).unique ⟨a.2, (conn ends univ).refl _⟩ ⟨b.2, Quotient.exact hab⟩)
    · intro q
      induction q using Quotient.ind with | _ v =>
      obtain ⟨z, ⟨hz, hc⟩, -⟩ := hZ v
      exact ⟨⟨z, hz⟩, Quotient.sound ((conn ends univ).symm hc)⟩
  rw [comps, ← Nat.card_congr (Equiv.ofBijective _ h)]
  simp

end TutteSandpile
