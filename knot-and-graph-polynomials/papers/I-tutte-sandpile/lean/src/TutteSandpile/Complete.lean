import TutteSandpile.Group

/-!
# Complete graphs (Theorem 4)

The sandpile group of the complete graph with `n` vertices is `(ℤ/n)^(n-2)`. For an odd prime `p` the
number `N[0,1]` of the complete graph with `p` vertices is `(p-1)/2` modulo `p`. The proof lets a cyclic
permutation of the vertices act on the connected edge sets with `p` edges. The sets that stay fixed are
the `(p-1)/2` cycles that consist of all edges with a given difference.
-/

open Finset

namespace TutteSandpile

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The edges of the complete graph on `V`. -/
abbrev KEdge := (⊤ : SimpleGraph V).edgeSet

/-- The complete graph on `V` as a map from edges to pairs of vertices. -/
abbrev Kends : KEdge V → Sym2 V := simpleEnds ⊤

omit [DecidableEq V] in
theorem K_conn [DecidableEq V] (u v : V) : conn (Kends V) univ u v := by
  by_cases h : u = v
  · subst h; exact (conn _ _).refl u
  · exact Relation.EqvGen.rel _ _ ⟨⟨s(u, v), h⟩, mem_univ _, rfl⟩

theorem comps_of_conn {V E : Type*} [Nonempty V] {ends : E → Sym2 V} {A : Finset E}
    (h : ∀ u v, conn ends A u v) : comps ends A = 1 := by
  rw [comps, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ (Classical.arbitrary V)⟩⟩
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Quotient.sound (h _ _)

theorem conn_of_comps {V E : Type*} {ends : E → Sym2 V} {A : Finset E}
    (h : comps ends A = 1) (u v : V) : conn ends A u v := by
  rw [comps, Nat.card_eq_one_iff_unique] at h
  exact Quotient.exact (h.1.elim (Quotient.mk (conn ends A) u) (Quotient.mk (conn ends A) v))

/-- **The sandpile group of the complete graph** with `n ≥ 2` vertices is `(ℤ/n)^(n-2)`. -/
theorem sandpile_complete (z : V) {r : ℕ} (hn : Fintype.card V = r + 2) :
    Nonempty (Sandpile (Kends V) (fun _ => (1 : ℤ)) {z} ≃+ (Fin r → ZMod (r + 2))) := by
  classical
  let I := {v : V // v ∉ ({z} : Finset V)}
  have hI : Fintype.card I = r + 1 := by
    have := Fintype.card_subtype_compl (fun v => v ∈ ({z} : Finset V))
    simp only [Fintype.card_coe, card_singleton] at this
    simp only [I]; omega
  have hne : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  let i₀ : I := Classical.arbitrary I
  let e : Fin r ≃ {i : I // i ≠ i₀} := (Fintype.equivFinOfCardEq (by
    have h : Fintype.card {i : I // i ≠ i₀} = Fintype.card I - Fintype.card {i : I // i = i₀} :=
      Fintype.card_subtype_compl (fun i : I => i = i₀)
    rw [Fintype.card_subtype_eq] at h
    omega)).symm
  let φ : (I → ℤ) →ₗ[ℤ] (Fin r → ZMod (r + 2)) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun x j => ((x (e j).1 - x i₀ : ℤ) : ZMod (r + 2))
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp; ring }
  have hφ : ∀ x j, φ x j = ((x (e j).1 - x i₀ : ℤ) : ZMod (r + 2)) := fun _ _ => rfl
  have hs : Function.Surjective φ := fun y => by
    refine ⟨fun i => if h : i ≠ i₀ then ((y (e.symm ⟨i, h⟩)).cast : ℤ) else 0, ?_⟩
    ext j
    rw [hφ]
    simp [(e j).2]
  have hL : ∀ (y : I → ℤ) (i : I), (redLap (Kends V) (fun _ => (1 : ℤ)) {z}).mulVecLin y i =
      (r + 2 : ℤ) * y i - ∑ j, y j := by
    intro y i
    have h1 : ∀ a b, lap (Kends V) (fun _ => (1 : ℤ)) a b = (if a = b then (r + 2 : ℤ) else 0) - 1 := by
      intro a b
      rw [lap_eq_lapMatrix, SimpleGraph.lapMatrix_top, Matrix.sub_apply, Matrix.natCast_apply, hn]
      simp
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, redLap, Matrix.submatrix_apply, h1,
      sub_mul, one_mul, sum_sub_distrib, ite_mul, zero_mul]
    congr 1
    rw [sum_eq_single i (fun b _ hb => ite_eq_right fun h => hb (Subtype.ext h.symm)) (by simp)]
    simp
  have hk : LinearMap.range (redLap (Kends V) (fun _ => (1 : ℤ)) {z}).mulVecLin = LinearMap.ker φ := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      ext j
      rw [hφ, hL, hL, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨y (e j).1 - y i₀, by push_cast; ring⟩
    · intro hx
      have h1 : ∀ i, ((r + 2 : ℕ) : ℤ) ∣ x i - x i₀ := by
        intro i
        by_cases h : i = i₀
        · simp [h]
        · have := congrFun hx (e.symm ⟨i, h⟩)
          rw [hφ, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
          simpa using this
      choose b hb using h1
      have hsum : ∑ j : I, (b j + (x i₀ + ∑ i, b i)) = ∑ i, b i + (r + 1) * (x i₀ + ∑ i, b i) := by
        rw [sum_add_distrib, sum_const, card_univ, hI, nsmul_eq_mul]; push_cast; ring
      refine ⟨fun i => b i + (x i₀ + ∑ i, b i), ?_⟩
      ext i
      rw [hL, hsum]
      have := hb i
      push_cast at this
      linear_combination -this
  exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hs)).toAddEquiv⟩

section Prime

variable {V} {p : ℕ} [Fact p.Prime] (lab : V ≃ ZMod p)

/-- The cyclic permutation of the vertices. -/
def rot : V ≃ V := lab.trans ((Equiv.addRight 1).trans lab.symm)

omit [Fintype V] [DecidableEq V] in
theorem lab_rot (v : V) : lab (rot lab v) = lab v + 1 := by simp [rot]

/-- The cyclic permutation of the edges. -/
def rotE : KEdge V ≃ KEdge V :=
  (SimpleGraph.Iso.completeGraph (rot lab)).mapEdgeSet

omit [Fintype V] [DecidableEq V] in
theorem rotE_val (e : KEdge V) : (rotE lab e).1 = Sym2.map (rot lab) e.1 := rfl

omit [Fintype V] [DecidableEq V] in
theorem rotE_iterate (n : ℕ) (e : KEdge V) :
    Sym2.map lab ((rotE lab)^[n] e).1 = Sym2.map (fun x => lab x + n) e.1 := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, rotE_val, Sym2.map_map]
    congr 1; ext v
    simp only [Function.comp_apply, lab_rot]; push_cast; ring

omit [Fintype V] [DecidableEq V] in
theorem rotE_iterate_p : (rotE lab)^[p] = id := by
  funext e
  apply Subtype.ext
  apply Sym2.map.injective lab.injective
  rw [rotE_iterate]; simp

omit [Fintype V] [DecidableEq V] in
theorem rotE_iterate_ne (hp : p ≠ 2) (e : KEdge V) {n : ℕ} (h0 : 0 < n) (hn : n < p) :
    (rotE lab)^[n] e ≠ e := by
  intro h
  have h1 := rotE_iterate lab n e
  rw [h] at h1
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt h0 hn
  obtain ⟨e, he⟩ := e
  induction e with | _ a b =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h1
  rcases h1 with ⟨h2, -⟩ | ⟨h2, h3⟩
  · exact hn0 (by linear_combination -h2)
  · have h4 : (2 : ZMod p) * n = 0 := by linear_combination -h2 - h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h5
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
    · exact hn0 h5

/-- The `p` edges obtained from `e` by the cyclic permutation. -/
def orb (e : KEdge V) : Finset (KEdge V) := (range p).image fun n => (rotE lab)^[n] e

omit [Fintype V] in
theorem card_orb (hp : p ≠ 2) (e : KEdge V) : #(orb lab e) = p := by
  have key : ∀ a b, a < b → b < p → (rotE lab)^[a] e ≠ (rotE lab)^[b] e := by
    intro a b hab hb h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show a + c + 1 = a + (c + 1) by ring, Function.iterate_add_apply] at h
    exact rotE_iterate_ne lab hp e (Nat.succ_pos c) (by omega)
      ((Function.Injective.iterate (rotE lab).injective a) h).symm
  rw [orb, card_image_of_injOn, card_range]
  intro a ha b hb h
  simp only [coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (key a b h1 hb)
  · exact h1
  · exact absurd h.symm (key b a h1 ha)

omit [Fintype V] in
theorem self_mem_orb (e : KEdge V) : e ∈ orb lab e :=
  mem_image.2 ⟨0, mem_range.2 (Nat.Prime.pos Fact.out), rfl⟩

omit [Fintype V] in
theorem orb_map (e : KEdge V) : (orb lab e).map (rotE lab).toEmbedding = orb lab e := by
  refine eq_of_subset_of_card_le (fun f hf => ?_) (by rw [card_map])
  obtain ⟨_, hg, rfl⟩ := mem_map.1 hf
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hg
  rw [mem_range] at hn
  change rotE lab ((rotE lab)^[n] e) ∈ _
  rw [← Function.iterate_succ_apply' (rotE lab)]
  by_cases h : n + 1 = p
  · rw [Nat.succ_eq_add_one, h, rotE_iterate_p]; exact self_mem_orb lab e
  · exact mem_image.2 ⟨n + 1, mem_range.2 (by omega), rfl⟩

omit [Fintype V] in
theorem orb_subset {A : Finset (KEdge V)} (hA : A.map (rotE lab).toEmbedding = A) {e : KEdge V}
    (he : e ∈ A) : orb lab e ⊆ A := by
  intro f hf
  obtain ⟨n, -, rfl⟩ := mem_image.1 hf
  clear hf
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hA]
    exact mem_map_of_mem (rotE lab).toEmbedding ih

omit [Fintype V] in
theorem orb_conn (e : KEdge V) (u v : V) : conn (Kends V) (orb lab e) u v := by
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ q : V × V, e.1 = s(q.1, q.2) := by
    induction h : e.1 with | _ a b => exact ⟨(a, b), rfl⟩
  have hne : lab b - lab a ≠ 0 := by
    intro h
    have h1 := e.2
    rw [hab] at h1
    exact h1 (lab.injective (sub_eq_zero.1 h)).symm
  -- one step along the cycle
  have step : ∀ x : ZMod p, conn (Kends V) (orb lab e) (lab.symm x) (lab.symm (x + (lab b - lab a))) := by
    intro x
    let n := (x - lab a).val
    have hn : ((n : ℕ) : ZMod p) = x - lab a := ZMod.natCast_zmod_val _
    refine Relation.EqvGen.rel _ _ ⟨(rotE lab)^[n] e, mem_image.2 ⟨n, mem_range.2 (ZMod.val_lt _), rfl⟩, ?_⟩
    apply Sym2.map.injective lab.injective
    rw [show Kends V ((rotE lab)^[n] e) = ((rotE lab)^[n] e).1 from rfl, rotE_iterate, hab]
    simp only [Sym2.map_mk, hn, Equiv.apply_symm_apply]
    rw [show lab a + (x - lab a) = x by ring, show lab b + (x - lab a) = x + (lab b - lab a) by ring]
  have steps : ∀ (n : ℕ) (x : ZMod p),
      conn (Kends V) (orb lab e) (lab.symm x) (lab.symm (x + n * (lab b - lab a))) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      refine (conn _ _).trans ih ?_
      have := step (x + n * (lab b - lab a))
      rwa [show x + n * (lab b - lab a) + (lab b - lab a) = x + (n + 1 : ℕ) * (lab b - lab a) by
        push_cast; ring] at this
  have := steps ((lab v - lab u) / (lab b - lab a)).val (lab u)
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hne] at this
  simpa using this

omit [Fintype V] [DecidableEq V] in
theorem conn_map {A : Finset (KEdge V)} {u v : V} (h : conn (Kends V) A u v) :
    conn (Kends V) (A.map (rotE lab).toEmbedding) (rot lab u) (rot lab v) := by
  change Relation.EqvGen _ u v at h
  induction h with
  | rel x y h =>
    obtain ⟨e, he, h1⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨rotE lab e, mem_map_of_mem (rotE lab).toEmbedding he, ?_⟩
    change (rotE lab e).1 = _
    rw [rotE_val, show e.1 = s(x, y) from h1]; rfl
  | refl x => exact (conn _ _).refl _
  | symm x y _ ih => exact (conn _ _).symm ih
  | trans x y z _ _ h1 h2 => exact (conn _ _).trans h1 h2

include lab in
open Classical in
/-- The number of connected sets of `p` edges in the complete graph with `p` vertices, modulo `p`. -/
theorem card_unicyclic (hp : p ≠ 2) :
    #{A : Finset (KEdge V) | (∀ u v, conn (Kends V) A u v) ∧ #A = p} ≡ (p - 1) / 2 [MOD p] := by
  have hpr : p.Prime := Fact.out
  have hV : Fintype.card V = p := by rw [Fintype.card_congr lab, ZMod.card]
  let X := {A : Finset (KEdge V) // (∀ u v, conn (Kends V) A u v) ∧ #A = p}
  let f : X → X := fun A => ⟨A.1.map (rotE lab).toEmbedding, fun u v => by
    have := conn_map lab (A.2.1 ((rot lab).symm u) ((rot lab).symm v))
    simpa using this, by rw [card_map]; exact A.2.2⟩
  have hf : ∀ (n : ℕ) (A : X), (f^[n] A).1 = A.1.image (rotE lab)^[n] := by
    intro n
    induction n with
    | zero => intro A; simp
    | succ n ih =>
      intro A
      rw [Function.iterate_succ_apply', Function.iterate_succ']
      change (f^[n] A).1.map (rotE lab).toEmbedding = _
      rw [ih, map_eq_image, image_image]; rfl
  have hfp : f^[p ^ 1] = id := by
    funext A
    apply Subtype.ext
    rw [hf, pow_one, rotE_iterate_p]; simp
  have h1 := Equiv.Perm.card_fixedPoints_modEq (p := p) hfp
  have h2 : #{A : Finset (KEdge V) | (∀ u v, conn (Kends V) A u v) ∧ #A = p} = Fintype.card X :=
    (Fintype.card_subtype _).symm
  rw [h2]
  refine h1.trans ?_
  -- the fixed sets and the edges: every edge lies in exactly one fixed set, and each has `p` edges
  let Y := f.fixedPoints
  have hY : ∀ A : Y, A.1.1.map (rotE lab).toEmbedding = A.1.1 := fun A => congrArg Subtype.val A.2
  have hbij : Function.Bijective (fun q : (Σ A : Y, {e // e ∈ A.1.1}) => q.2.1) := by
    constructor
    · rintro ⟨A, e, he⟩ ⟨B, e', he'⟩ h
      obtain rfl : e = e' := h
      have hA := eq_of_subset_of_card_le (orb_subset lab (hY A) he) (by rw [card_orb lab hp, A.1.2.2])
      have hB := eq_of_subset_of_card_le (orb_subset lab (hY B) he') (by rw [card_orb lab hp, B.1.2.2])
      obtain rfl : A = B := Subtype.ext (Subtype.ext (hA.symm.trans hB))
      rfl
    · intro e
      exact ⟨⟨⟨⟨orb lab e, orb_conn lab e, card_orb lab hp e⟩, Subtype.ext (orb_map lab e)⟩,
        e, self_mem_orb lab e⟩, rfl⟩
  have h3 := Fintype.card_congr (Equiv.ofBijective _ hbij)
  rw [Fintype.card_sigma, sum_congr rfl fun A _ => (Fintype.card_coe A.1.1).trans A.1.2.2, sum_const,
    card_univ, smul_eq_mul, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV, Nat.choose_two_right] at h3
  obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := (hpr.eq_two_or_odd'.resolve_left hp)
  have h4 : p * (p - 1) / 2 = q * p := by
    rw [show p * (p - 1) = q * p * 2 by rw [show p - 1 = 2 * q by omega]; ring]
    simp
  rw [h4] at h3
  have h5 := Nat.eq_of_mul_eq_mul_right hpr.pos h3
  rw [show (p - 1) / 2 = q by omega, ← h5]

include lab in
/-- **`N[0,1]` of the complete graph with `p` vertices is `(p-1)/2` modulo `p`.** -/
theorem N_zero_one_modEq (hp : p ≠ 2) :
    N (Kends V) (fun _ => (1 : ℤ)) 0 1 ≡ ((p - 1) / 2 : ℕ) [ZMOD p] := by
  classical
  have hV : Fintype.card V = p := by rw [Fintype.card_congr lab, ZMod.card]
  have : Nonempty V := ⟨lab.symm 0⟩
  have hu : comps (Kends V) univ = 1 := comps_of_conn (K_conn V)
  have h : N (Kends V) (fun _ => (1 : ℤ)) 0 1 =
      (#{A : Finset (KEdge V) | (∀ u v, conn (Kends V) A u v) ∧ #A = p} : ℕ) := by
    rw [N, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr (filter_congr fun A _ => ?_) fun A _ => by simp
    rw [hu, hV, add_zero]
    exact ⟨fun h => ⟨conn_of_comps h.1, by omega⟩, fun h => ⟨comps_of_conn h.1, by
      rw [comps_of_conn h.1, h.2]⟩⟩
  rw [h]
  exact Int.natCast_modEq_iff.2 (card_unicyclic lab hp)

end Prime

/-- **Theorem 4.** Let `p` be a prime and let `V` have `p` elements. For every `k` with `k + 2 < p` the
number `N[0,1]` of the complete graph on `V` does not lie in the Fitting ideal of index `k` of the
sandpile group. For `p ≥ 5` and `k = 2` the statement of Theorem 1 is false for this graph. -/
theorem complete_not_mem {p : ℕ} (hp : p.Prime) (hV : Fintype.card V = p) (z : V) {k : ℕ}
    (hk : k + 2 < p) :
    N (Kends V) (fun _ => (1 : ℤ)) 0 1 ∉
      TauCeti.fittingIdeal ℤ (Sandpile (Kends V) (fun _ => (1 : ℤ)) {z}) k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  obtain ⟨e⟩ := sandpile_complete V z hV
  let lab : V ≃ ZMod (r + 2) := Fintype.equivOfCardEq (by rw [hV, ZMod.card])
  rw [fittingIdeal_zmod (fun _ : Fin r => r + 2) (fun _ _ _ => dvd_rfl) e, Ideal.mem_span_singleton]
  intro h
  have h1 : ((r + 2 : ℕ) : ℤ) ∣ N (Kends V) (fun _ => (1 : ℤ)) 0 1 := by
    refine dvd_trans ?_ h
    rw [prod_const, card_univ, Fintype.card_fin]
    exact Int.natCast_dvd_natCast.2 (dvd_pow_self _ (by omega))
  have h2 := (N_zero_one_modEq lab (by omega)).symm.trans (Int.modEq_zero_iff_dvd.2 h1)
  rw [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast] at h2
  have := Nat.le_of_dvd (by omega) h2
  omega

/-- **Theorem 4 for the coefficient `c₁ = N[0,1] - N[1,0]`.** Theorem 3 gives `p ∣ N[1,0]` for `p ≥ 5`, so
`c₁` is `(p-1)/2` modulo `p` as well. -/
theorem complete_c1 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hV : Fintype.card V = p) (z : V) :
    N (Kends V) (fun _ => (1 : ℤ)) 0 1 - N (Kends V) (fun _ => (1 : ℤ)) 1 0 ≡ ((p - 1) / 2 : ℕ) [ZMOD p] ∧
    ∀ k, k + 2 < p → N (Kends V) (fun _ => (1 : ℤ)) 0 1 - N (Kends V) (fun _ => (1 : ℤ)) 1 0 ∉
      TauCeti.fittingIdeal ℤ (Sandpile (Kends V) (fun _ => (1 : ℤ)) {z}) k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  obtain ⟨e⟩ := sandpile_complete V z hV
  let lab : V ≃ ZMod (r + 2) := Fintype.equivOfCardEq (by rw [hV, ZMod.card])
  have h1 := pow_dvd_N (Kends V) (fun _ => (1 : ℤ)) (isRootSet_singleton (K_conn V) z) e.toAddMonoidHom
    e.surjective 1
  have h2 : ((r + 2 : ℕ) : ℤ) ∣ N (Kends V) (fun _ => (1 : ℤ)) 1 0 :=
    dvd_trans (dvd_pow_self _ (by omega)) h1
  have h3 : N (Kends V) (fun _ => (1 : ℤ)) 0 1 - N (Kends V) (fun _ => (1 : ℤ)) 1 0 ≡
      ((r + 2 - 1) / 2 : ℕ) [ZMOD (r + 2 : ℕ)] := by
    simpa using (N_zero_one_modEq lab (by omega)).sub (Int.modEq_zero_iff_dvd.2 h2)
  refine ⟨h3, fun k hk h => ?_⟩
  rw [fittingIdeal_zmod (fun _ : Fin r => r + 2) (fun _ _ _ => dvd_rfl) e, Ideal.mem_span_singleton] at h
  rw [prod_const, card_univ, Fintype.card_fin] at h
  have h4 := dvd_trans (Int.natCast_dvd_natCast.2 (dvd_pow_self (r + 2) (by omega : r - k ≠ 0))) h
  have h5 := h3.symm.trans (Int.modEq_zero_iff_dvd.2 h4)
  rw [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast] at h5
  have := Nat.le_of_dvd (by omega) h5
  omega

end TutteSandpile
