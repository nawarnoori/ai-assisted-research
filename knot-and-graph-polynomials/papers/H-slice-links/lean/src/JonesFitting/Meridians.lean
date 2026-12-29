import JonesFitting.Existence

/-!
# Theorem 1 for closed braids

`LinkData w Γ x` says that `x` is a colouring of the closed braid `w` by conjugation in the group `Γ`; the group of
the closure with its Wirtinger generators is an example (`closedBraidGroup`). If condition (M) of the paper
holds for this group, the Jones polynomial vanishes at `t = -1` to the order `μ - 1` exactly.
-/

open ExteriorAlgebra Module TauCeti TauCeti.KnotTheory

namespace JonesFitting

open Super

/-! ### The Grassmann algebra over the 2-adic integers -/

section padic

variable {r : ℕ}

/-- A basis of the Grassmann algebra. -/
noncomputable def grBasis (R : Type*) [CommRing R] (r : ℕ) : Basis (Finset (Fin r)) R (Gr R (Fin r)) :=
  (Pi.basisFun R (Fin r)).ExteriorAlgebra

theorem cg_iff {R : Type*} [CommRing R] {m : ℕ} {a b : Gr R (Fin r)} :
    Cg m a b ↔ ∀ i, (2 : R) ^ m ∣ (grBasis R r).repr a i - (grBasis R r).repr b i := by
  have h2 : ∀ e : Gr R (Fin r), 2 ^ m * e = (2 : R) ^ m • e := fun e => by
    rw [Algebra.smul_def, map_pow, map_ofNat]
  constructor
  · rintro ⟨e, he⟩ i
    rw [← Finsupp.sub_apply, ← map_sub, he, h2, map_smul]
    exact ⟨_, rfl⟩
  · intro h
    choose e he using h
    refine ⟨∑ i, e i • grBasis R r i, (grBasis R r).ext_elem fun i => ?_⟩
    rw [h2, map_sub, Finsupp.sub_apply, he, map_smul, Finsupp.smul_apply, Basis.repr_sum_self]
    rfl

theorem noTwo_of_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R] :
    NoTwo R (Fin r → R) := by
  intro b hb
  refine (grBasis R r).ext_elem fun i => ?_
  have h : (2 : R) • b = 0 := by rw [Algebra.smul_def, map_ofNat]; exact hb
  have h1 := congrArg (fun c => (grBasis R r).repr c i) h
  simp only [map_smul, Finsupp.smul_apply, map_zero, Finsupp.zero_apply, smul_eq_mul] at h1 ⊢
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

theorem smodEq_iff {m : ℕ} {a b : ℤ_[2]} :
    a ≡ b [SMOD (IsLocalRing.maximalIdeal ℤ_[2] ^ m • ⊤ : Submodule ℤ_[2] ℤ_[2])] ↔
      (2 : ℤ_[2]) ^ m ∣ a - b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  norm_num

theorem padic_separated (b : Gr ℤ_[2] (Fin r)) (h : ∀ m, Cg m b 0) : b = 0 := by
  refine (grBasis ℤ_[2] r).ext_elem fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  refine IsHausdorff.haus (I := IsLocalRing.maximalIdeal ℤ_[2]) inferInstance _ fun m => ?_
  rw [smodEq_iff]
  simpa using cg_iff.1 (h m) i

theorem padic_complete (s : ℕ → Gr ℤ_[2] (Fin r)) (h : ∀ m, Cg m (s (m + 1)) (s m)) :
    ∃ b, ∀ m, Cg m b (s m) := by
  have h1 : ∀ i, ∃ L : ℤ_[2], ∀ m, (2 : ℤ_[2]) ^ m ∣ (grBasis ℤ_[2] r).repr (s m) i - L := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[2])
      (fun m => (grBasis ℤ_[2] r).repr (s m) i) (by
        intro m k hmk
        rw [smodEq_iff]
        induction k, hmk using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have h3 := (pow_dvd_pow (2 : ℤ_[2]) hk).trans (cg_iff.1 (h k) i)
          have h4 := dvd_sub ih h3
          convert h4 using 1; ring)
    exact ⟨L, fun m => smodEq_iff.1 (hL m)⟩
  choose L hL using h1
  refine ⟨∑ i, L i • grBasis ℤ_[2] r i, fun m => cg_iff.2 fun i => ?_⟩
  rw [Basis.repr_sum_self]
  exact (dvd_sub_comm).1 (hL i m)

end padic

/-! ### Extension of scalars -/

theorem exists_baseChange (r : ℕ) : ∃ F : Gr ℤ_[2] (Fin r) →+* Gr ℚ_[2] (Fin r),
    (∀ i, F (gen1 ℤ_[2] i) = gen1 ℚ_[2] i) ∧ ∀ b, F (hat b) = hat (F b) := by
  have hsm : ∀ (k : ℤ_[2]) (b : Gr ℚ_[2] (Fin r)), k • b = algebraMap ℤ_[2] ℚ_[2] k • b := fun k b =>
    (algebraMap_smul ℚ_[2] k b).symm
  let F : Gr ℤ_[2] (Fin r) →ₐ[ℤ_[2]] Gr ℚ_[2] (Fin r) := grLift (gen1 ℚ_[2]) gg_comm gg_mul_self
  have hF : ∀ i, F (gen1 ℤ_[2] i) = gen1 ℚ_[2] i := fun i => grLift_gg _ _ _ i
  refine ⟨F.toRingHom, hF, fun b => ?_⟩
  change F (hat b) = hat (F b)
  induction b using gr_induction with
  | h1 k =>
    rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2], AlgHom.commutes]
  | h2 a b ha hb => simp only [map_add, ha, hb]
  | h3 k a ha => rw [map_smul, map_smul, map_smul, hsm, hsm, map_smul, ha]
  | h4 i a ha => simp only [map_mul, hat_gg, map_neg, hF, ha]

section map

variable {R M R' M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing R']
  [AddCommGroup M'] [Module R' M'] (F : ExteriorAlgebra R M →+* ExteriorAlgebra R' M')

/-- The image of a triple. -/
def mapT (p : Tr R M) : Tr R' M' := (F p.1, F p.2.1, F p.2.2)

theorem mapT_refl (p v : Tr R M) : mapT F (refl p v) = refl (mapT F p) (mapT F v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [mapT, Super.refl, sm, form, Prod.fst_sub, Prod.snd_sub, map_sub, map_mul, map_add, map_ofNat]

theorem mapT_colWord {n : ℕ} (w : BraidWord (n + 1)) : ∀ Q : ℕ → Tr R M,
    colWord (fun i => mapT F (Q i)) w = fun i => mapT F (colWord Q w i) := by
  induction w with
  | nil => exact fun Q => rfl
  | cons l w ih =>
    intro Q
    rw [colWord, colWord, ← ih]
    congr 1
    funext i
    simp only [colAct]
    split_ifs <;> simp only [mapT_refl]

end map

/-! ### The main theorem -/

/-- A colouring of the closed braid by conjugation in a group `Γ`, with a choice of one place on each of `k + 1`
components, the first of them the place `0`. The unused places `i > n` have the value `x 0`. -/
structure LinkData {n : ℕ} (w : BraidWord (n + 1)) (Γ : Type*) [Group Γ] (x : ℕ → Γ) (k : ℕ)
    (idx : Fin (k + 1) → ℕ) : Prop where
  /-- The relations of the link group: the braid maps the sequence to itself. -/
  closed : grpWord x w = x
  idx_zero : idx 0 = 0
  idx_le : ∀ j, idx j ≤ n
  /-- Every generator is conjugate to one of the chosen ones. -/
  conj : ∀ i, ∃ j, IsConj (x (idx j)) (x i)

/-- The points at the chosen places: `(1, 0, 0)` and points whose coordinates are the generators. -/
noncomputable def anchor (k : ℕ) (j : Fin (k + 1)) : Tr ℤ_[2] (Fin (2 * k) → ℤ_[2]) :=
  if h : (j : ℕ) = 0 then (1, 0, 0)
  else toPt (gen1 ℤ_[2] ⟨2 * (j - 1), by omega⟩, gen1 ℤ_[2] ⟨2 * (j - 1) + 1, by omega⟩)

theorem anchor_isPt (k : ℕ) (j : Fin (k + 1)) : IsPt (anchor k j) := by
  unfold anchor
  split_ifs
  · exact ⟨⟨by simp, by simp, by simp⟩, by simp⟩
  · exact isPt_toPt (hat_gg _) (hat_gg _)

/-- **Lemma 4 for closed braids.** Condition (M) gives a colouring by the supersphere with `2 k` parameters. -/
theorem LinkData.exists_colouring {n : ℕ} {w : BraidWord (n + 1)} {Γ : Type*} [Group Γ] {x : ℕ → Γ}
    {k : ℕ} {idx : Fin (k + 1) → ℕ} (h : LinkData w Γ x k idx)
    (hM : CondM (FreeGroup.lift fun j => x (idx j))) : ∃ q, Colouring ℚ_[2] w (2 * k) q := by
  obtain ⟨Q, hQ, hw, hj⟩ := JonesFitting.exists_colouring noTwo_of_charZero padic_separated
    padic_complete w h.closed hM h.conj (anchor_isPt k)
  obtain ⟨F, hF, hFh⟩ := exists_baseChange (2 * k)
  refine ⟨fun i => mapT F (Q i), fun i => ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · simp only [mapT]; rw [← hFh, (hQ i).e]
  · simp only [mapT]; rw [← hFh, (hQ i).o1, map_neg]
  · simp only [mapT]; rw [← hFh, (hQ i).o2, map_neg]
  · simp only [mapT]; rw [(hQ i).pt, map_sub, map_mul, map_one]
  · have h1 := hj 0
    rw [h.idx_zero] at h1
    rw [h1]; simp [mapT, anchor]
  · rw [mapT_colWord, hw]
  · -- the generators are coordinates of values
    set S := Algebra.adjoin ℚ_[2] {b | ∃ i ≤ n, b = (mapT F (Q i)).2.1 ∨ b = (mapT F (Q i)).2.2}
    have h1 : ∀ i : Fin (2 * k), gen1 ℚ_[2] i ∈ S := by
      intro i
      let j : Fin (k + 1) := ⟨(i : ℕ) / 2 + 1, by omega⟩
      have h2 := hj j
      have h3 : anchor k j = toPt (gen1 ℤ_[2] ⟨2 * ((i : ℕ) / 2), by omega⟩,
          gen1 ℤ_[2] ⟨2 * ((i : ℕ) / 2) + 1, by omega⟩) := by
        rw [anchor, dif_neg (by simp [j])]; simp [j]
      refine Algebra.subset_adjoin ⟨idx j, h.idx_le j, ?_⟩
      rw [h2, h3]
      rcases Nat.mod_two_eq_zero_or_one i with h4 | h4
      · right
        simp only [mapT, toPt, hF]; congr 1; ext; simp; omega
      · left
        simp only [mapT, toPt, hF]; congr 1; ext; simp; omega
    rw [eq_top_iff]
    intro b _
    induction b using gr_induction with
    | h1 k => exact Subalgebra.algebraMap_mem _ _
    | h2 a b ha hb => exact Subalgebra.add_mem _ (ha trivial) (hb trivial)
    | h3 k a ha => exact Subalgebra.smul_mem _ (ha trivial) _
    | h4 i a ha => exact Subalgebra.mul_mem _ (h1 i) (ha trivial)

/-- **Theorem 1 for closed braids.** Let `x` be a colouring of the closed braid `w` by conjugation in a group `Γ`
(for example the Wirtinger generators in the group of the closure), let the closure have `μ` components, and let
one place be chosen on each component. If the chosen elements satisfy condition (M), that is, the homomorphism
from the free group is an isomorphism modulo every term of the lower central series, then the Jones
polynomial vanishes at `t = -1` to the order `μ - 1` exactly. -/
theorem order_eq_of_condM {n : ℕ} (w : BraidWord (n + 1)) {Γ : Type*} [Group Γ] {x : ℕ → Γ}
    {idx : Fin (numComponents w - 1 + 1) → ℕ} (h : LinkData w Γ x (numComponents w - 1) idx)
    (hM : CondM (FreeGroup.lift fun j => x (idx j))) {m : ℤ} {c : Polynomial ℤ}
    (hV : IsExpansion w.closure.jonesPolynomial m c) :
    Polynomial.X ^ (numComponents w - 1) ∣ c ∧ Odd (c.coeff (numComponents w - 1)) ∧
      ¬ Polynomial.X ^ numComponents w ∣ c := by
  obtain ⟨q, hq⟩ := h.exists_colouring hM
  exact order_eq_of_colouring w hq hV

/-- The second half of Theorem 1: the quotient by the Jones polynomial of the trivial link. -/
theorem quotient_of_condM {n : ℕ} (w : BraidWord (n + 1)) {Γ : Type*} [Group Γ] {x : ℕ → Γ}
    {idx : Fin (numComponents w - 1 + 1) → ℕ} (h : LinkData w Γ x (numComponents w - 1) idx)
    (hM : CondM (FreeGroup.lift fun j => x (idx j))) :
    ∃ W : LaurentPolynomial ℤ, w.closure.jonesPolynomial =
        (BraidWord.closure ([] : BraidWord (numComponents w - 1 + 1))).jonesPolynomial * inT W ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 W = 1 ∧
      Odd (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) W) := by
  obtain ⟨q, hq⟩ := h.exists_colouring hM
  exact quotient_of_colouring w hq

/-! ### The group of a closed braid -/

/-- The sequence of the free generators; the unused places have the value of the first one. -/
def freeSeq (n : ℕ) (i : ℕ) : FreeGroup (Fin (n + 1)) :=
  if h : i < n + 1 then FreeGroup.of ⟨i, h⟩ else FreeGroup.of 0

/-- The group with one generator for each strand and the relations that the braid maps the sequence of the
generators to itself. By a classical theorem of Artin this is the group of the closure; that theorem is
not proved here. -/
def closedBraidGroup {n : ℕ} (w : BraidWord (n + 1)) : Type :=
  PresentedGroup (Set.range fun i => grpWord (freeSeq n) w i * (freeSeq n i)⁻¹)

instance {n : ℕ} (w : BraidWord (n + 1)) : Group (closedBraidGroup w) :=
  inferInstanceAs (Group (PresentedGroup _))

/-- The generators of this group. -/
def strandGen {n : ℕ} (w : BraidWord (n + 1)) (i : ℕ) : closedBraidGroup w :=
  PresentedGroup.mk _ (freeSeq n i)

theorem map_grpWord {Γ Γ' : Type*} [Group Γ] [Group Γ'] (f : Γ →* Γ') {n : ℕ} (w : BraidWord (n + 1)) :
    ∀ g : ℕ → Γ, grpWord (fun i => f (g i)) w = fun i => f (grpWord g w i) := by
  induction w with
  | nil => exact fun g => rfl
  | cons l w ih =>
    intro g
    rw [grpWord, grpWord, ← ih]
    congr 1
    funext i
    simp only [grpAct]
    split_ifs <;> simp only [map_mul, map_inv]

/-- The generators satisfy the relations. -/
theorem strandGen_closed {n : ℕ} (w : BraidWord (n + 1)) : grpWord (strandGen w) w = strandGen w := by
  let f : FreeGroup (Fin (n + 1)) →* closedBraidGroup w := PresentedGroup.mk _
  have h := map_grpWord f w (freeSeq n)
  refine h.trans (funext fun i => ?_)
  have h1 : f (grpWord (freeSeq n) w i * (freeSeq n i)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨i, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

/-! ### The hypotheses can be satisfied -/

theorem numComponents_nil (n : ℕ) : numComponents ([] : BraidWord (n + 1)) = n + 1 := by
  rw [numComponents, BraidWord.toBraid_nil]; exact MarkovBraid.componentCount_one n

/-- The braid without crossings satisfies all hypotheses, with the free group. -/
theorem linkData_nil (n : ℕ) : LinkData ([] : BraidWord (n + 1)) (FreeGroup (Fin (n + 1))) (freeSeq n) n
      (fun j => (j : ℕ)) ∧
    CondM (FreeGroup.lift fun j : Fin (n + 1) => freeSeq n (j : ℕ)) := by
  refine ⟨⟨rfl, rfl, fun j => by omega, fun i => ?_⟩, ?_⟩
  · by_cases h : i < n + 1
    · exact ⟨⟨i, h⟩, IsConj.refl _⟩
    · refine ⟨0, ?_⟩
      have : freeSeq n i = freeSeq n ((0 : Fin (n + 1)) : ℕ) := by simp [freeSeq, h]
      rw [this]
  · have h1 : (FreeGroup.lift fun j : Fin (n + 1) => freeSeq n (j : ℕ)) = MonoidHom.id _ := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      have hj : (j : ℕ) < n + 1 := j.isLt
      simp only [FreeGroup.lift_apply_of, freeSeq, hj, dite_true, Fin.eta, MonoidHom.id_apply]
    intro m
    rw [h1]
    constructor
    · intro a b hab
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact hab
    · intro a
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      exact ⟨QuotientGroup.mk a, rfl⟩

end JonesFitting
