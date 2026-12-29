import JonesFitting.Colouring

/-!
# Colourings from meridians (the algebraic part of Lemma 4)

`Γ` is a group with a colouring `x` of a closed braid by conjugation: the relations of the link group. If some of
the `x i` give a homomorphism from a free group to `Γ` that is an isomorphism modulo every term of the lower
central series, then the closed braid has a colouring by the supersphere with arbitrary values at these places.

The reflections are congruent to the identity modulo 2. So the group they generate has a lower central series
whose `m`-th term is congruent to the identity modulo `2 ^ (m + 1)`. This replaces the finite 2-groups of the paper.
-/

open ExteriorAlgebra

namespace JonesFitting

namespace Super

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-! ### Congruences modulo powers of 2 -/

/-- Congruence modulo `2 ^ m`. -/
def Cg (m : ℕ) (a b : ExteriorAlgebra R M) : Prop := ∃ e, a - b = 2 ^ m * e

theorem two_pow_comm (m : ℕ) (a : ExteriorAlgebra R M) : a * 2 ^ m = 2 ^ m * a := by
  have := (Nat.cast_commute (2 ^ m) a).eq
  push_cast at this; exact this.symm

theorem Cg.refl (m : ℕ) (a : ExteriorAlgebra R M) : Cg m a a := ⟨0, by simp⟩

theorem Cg.symm {m : ℕ} {a b : ExteriorAlgebra R M} (h : Cg m a b) : Cg m b a := by
  obtain ⟨e, h⟩ := h; exact ⟨-e, by rw [mul_neg, ← h, neg_sub]⟩

theorem Cg.trans {m : ℕ} {a b c : ExteriorAlgebra R M} (h : Cg m a b) (h' : Cg m b c) : Cg m a c := by
  obtain ⟨e, h⟩ := h; obtain ⟨e', h'⟩ := h'
  exact ⟨e + e', by rw [mul_add, ← h, ← h']; abel⟩

theorem Cg.sub {m : ℕ} {a b c d : ExteriorAlgebra R M} (h : Cg m a b) (h' : Cg m c d) :
    Cg m (a - c) (b - d) := by
  obtain ⟨e, h⟩ := h; obtain ⟨e', h'⟩ := h'
  exact ⟨e - e', by rw [mul_sub, ← h, ← h']; abel⟩

theorem Cg.add {m : ℕ} {a b c d : ExteriorAlgebra R M} (h : Cg m a b) (h' : Cg m c d) :
    Cg m (a + c) (b + d) := by
  obtain ⟨e, h⟩ := h; obtain ⟨e', h'⟩ := h'
  exact ⟨e + e', by rw [mul_add, ← h, ← h']; abel⟩

theorem Cg.mul {m : ℕ} {a b c d : ExteriorAlgebra R M} (h : Cg m a b) (h' : Cg m c d) :
    Cg m (a * c) (b * d) := by
  obtain ⟨e, h⟩ := h; obtain ⟨e', h'⟩ := h'
  refine ⟨e * c + b * e', ?_⟩
  rw [mul_add, ← mul_assoc, ← h, ← mul_assoc (2 ^ m), ← two_pow_comm, mul_assoc b, ← h']
  noncomm_ring

theorem Cg.mono {m k : ℕ} (hk : k ≤ m) {a b : ExteriorAlgebra R M} (h : Cg m a b) : Cg k a b := by
  obtain ⟨e, h⟩ := h
  exact ⟨2 ^ (m - k) * e, by rw [h, ← mul_assoc, ← pow_add]; congr 2; omega⟩

theorem Cg.hat {m : ℕ} {a b : ExteriorAlgebra R M} (h : Cg m a b) :
    Cg m (JonesFitting.hat a) (JonesFitting.hat b) := by
  obtain ⟨e, h⟩ := h
  exact ⟨JonesFitting.hat e, by rw [← map_sub, h, map_mul, map_pow, map_ofNat]⟩

/-- Cancellation of a factor 2. -/
theorem Cg.half (h2 : NoTwo R M) {m : ℕ} {a b : ExteriorAlgebra R M} (h : Cg (m + 1) (2 * a) (2 * b)) :
    Cg m a b := by
  obtain ⟨e, h⟩ := h
  refine ⟨e, sub_eq_zero.1 (h2 _ ?_)⟩
  rw [mul_sub, mul_sub, h, pow_succ', mul_assoc, sub_self]

/-- Congruence of triples. -/
def Ct (m : ℕ) (p q : Tr R M) : Prop := Cg m p.1 q.1 ∧ Cg m p.2.1 q.2.1 ∧ Cg m p.2.2 q.2.2

theorem Ct.symm {m : ℕ} {p q : Tr R M} (h : Ct m p q) : Ct m q p := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Ct.trans {m : ℕ} {p q r : Tr R M} (h : Ct m p q) (h' : Ct m q r) : Ct m p r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem Ct.form {m : ℕ} {p q p' q' : Tr R M} (h : Ct m p p') (h' : Ct m q q') :
    Cg m (form p q) (form p' q') :=
  ((h.1.mul h'.1).add (h.2.1.mul h'.2.2)).sub (h.2.2.mul h'.2.1)

theorem Ct.reflect {m : ℕ} {p q p' q' : Tr R M} (h : Ct m p p') (h' : Ct m q q') :
    Ct m (refl p q) (refl p' q') := by
  have h1 := (Cg.refl m (2 : ExteriorAlgebra R M)).mul (h.form h')
  exact ⟨(h1.mul h.1).sub h'.1, (h1.mul h.2.1).sub h'.2.1, (h1.mul h.2.2).sub h'.2.2⟩

/-- **A reflection determines its point, with precision.** If two reflections agree modulo `2 ^ (m + 1)`, their
points agree modulo `2 ^ m`. -/
theorem point_of_refl (h2 : NoTwo R M) {m : ℕ} {p q : Tr R M} (hp : IsPt p) (hq : IsPt q)
    (h : ∀ v, IsVec v → Ct (m + 1) (refl p v) (refl q v)) : Ct m p q := by
  have h1 := h q hq.toIsVec
  rw [refl_self h2 hq] at h1
  set c := form p q with hc
  have hce : hat c = c := hat_form hp.toIsVec hq.toIsVec
  have h5 : ∀ a b : ExteriorAlgebra R M, Cg (m + 1) (2 * c * a - b) b → Cg m (c * a) b := by
    intro a b hab
    refine Cg.half h2 ?_
    have := hab.add (Cg.refl _ b)
    rwa [sub_add_cancel, mul_assoc, ← two_mul] at this
  have h3 : Ct m (sm c p) q := ⟨h5 _ _ h1.1, h5 _ _ h1.2.1, h5 _ _ h1.2.2⟩
  have h6 : Cg m (c * c) 1 := by
    have := h3.form h3
    rwa [form_sm_left, form_sm_right hce, form_self h2 hp, mul_one, form_self h2 hq] at this
  set a := p.2.1 * p.2.2 with ha
  have haa : a * a = 0 := by
    rw [ha, mul_assoc, ← mul_assoc p.2.2, odd_anticomm hp.o2 hp.o1, neg_mul, mul_neg, mul_assoc,
      ← mul_assoc, odd_sq h2 hp.o1, zero_mul, neg_zero]
  have h8 : Cg m (q.2.1 * q.2.2) a := by
    have h7 := (h3.2.1.mul h3.2.2).symm
    have h9 : (sm c p).2.1 * (sm c p).2.2 = c * c * a := by
      change c * p.2.1 * (c * p.2.2) = _
      rw [mul_assoc, ← mul_assoc p.2.1, ← even_mul hce p.2.1, mul_assoc, ← mul_assoc]
    rw [h9] at h7
    have := h6.mul (Cg.refl m a)
    rw [one_mul] at this
    exact h7.trans this
  have h9 : Cg m (c * (1 - a)) (1 - a) := by
    have h10 := h3.1
    change Cg m (c * p.1) q.1 at h10
    rw [hp.pt, hq.pt] at h10
    exact h10.trans ((Cg.refl m 1).sub h8)
  have h11 : Cg m c 1 := by
    have h12 : (1 - a) * (1 + a) = 1 := by
      rw [sub_mul, mul_add, mul_add, haa]; simp
    have := h9.mul (Cg.refl m (1 + a))
    rwa [mul_assoc, h12, mul_one] at this
  have h13 : ∀ a b : ExteriorAlgebra R M, Cg m (c * a) b → Cg m a b := fun a b hab => by
    have := h11.symm.mul (Cg.refl m a)
    rw [one_mul] at this
    exact this.trans hab
  exact ⟨h13 _ _ h3.1, h13 _ _ h3.2.1, h13 _ _ h3.2.2⟩

/-! ### The group of the reflections -/

variable (R M) in
/-- The abelian group of the vectors. -/
def vecs : AddSubgroup (Tr R M) where
  carrier := {v | IsVec v}
  add_mem' := by
    intro p q hp hq
    exact ⟨by simp [hp.e, hq.e], by simp [hp.o1, hq.o1]; abel, by simp [hp.o2, hq.o2]; abel⟩
  zero_mem' := ⟨by simp, by simp, by simp⟩
  neg_mem' := by
    intro p hp
    exact ⟨by simp [hp.e], by simp [hp.o1], by simp [hp.o2]⟩

theorem refl_sub (p v w : Tr R M) : refl p (v - w) = refl p v - refl p w := by
  rw [refl, refl, refl, form_sub_right, mul_sub]
  have : sm (2 * form p v - 2 * form p w) p = sm (2 * form p v) p - sm (2 * form p w) p := by
    simp [sm, sub_mul]
  rw [this]; abel

theorem refl_sm {e : ExteriorAlgebra R M} (he : hat e = e) (p v : Tr R M) :
    refl p (sm e v) = sm e (refl p v) := by
  rw [refl, refl, form_sm_right he, sm_sub]
  congr 1
  have : ∀ z, 2 * (e * form p v) * z = e * (2 * form p v * z) := fun z => by
    rw [← mul_assoc, ← even_mul he 2]; simp only [mul_assoc]
  simp only [sm, this]

/-- A reflection maps points to points. -/
theorem refl_isPt (h2 : NoTwo R M) {p q : Tr R M} (hp : IsPt p) (hq : IsPt q) : IsPt (refl p q) := by
  refine ⟨hp.toIsVec.refl hq.toIsVec, ?_⟩
  rw [← toPt_of_isPt hp, ← toPt_of_isPt hq]
  have h : Odd4 p.2.2 q.2.2 p.2.1 q.2.1 := ⟨hp.o2, hq.o2, hp.o1, hq.o1⟩
  generalize p.2.2 = a at h ⊢
  generalize q.2.2 = b at h ⊢
  generalize p.2.1 = c at h ⊢
  generalize q.2.1 = d at h ⊢
  simp only [toPt, refl, sm, form, Prod.fst_sub, Prod.snd_sub]
  sort4 h, h2
  first | abel1 | (rw [← one_add_one_eq_two]; abel1)

/-- The reflection as an automorphism of the abelian group of the vectors. -/
def reflE (h2 : NoTwo R M) (p : Tr R M) (hp : IsPt p) : vecs R M ≃ₗ[ℤ] vecs R M :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun v => ⟨refl p v.1, hp.toIsVec.refl v.2⟩
      invFun := fun v => ⟨refl p v.1, hp.toIsVec.refl v.2⟩
      left_inv := fun v => Subtype.ext (refl_refl h2 hp v.2)
      right_inv := fun v => Subtype.ext (refl_refl h2 hp v.2)
      map_add' := fun v w => Subtype.ext (by
        change refl p (v.1 + w.1) = refl p v.1 + refl p w.1
        have h1 := refl_sub p (v.1 + w.1) w.1
        rw [add_sub_cancel_right] at h1
        rw [h1]; abel) }

theorem reflE_apply (h2 : NoTwo R M) (p : Tr R M) (hp : IsPt p) (v : vecs R M) :
    (reflE h2 p hp v).1 = refl p v.1 := rfl

variable (R M) in
/-- The automorphisms that are linear over the even elements, preserve the form and the supersphere, and are
congruent to the identity modulo 2. -/
def good : Subgroup (vecs R M ≃ₗ[ℤ] vecs R M) where
  carrier := {g | (∀ (e : ExteriorAlgebra R M) (he : hat e = e) (v : vecs R M),
      (g ⟨sm e v.1, v.2.sm he⟩).1 = sm e (g v).1) ∧
    (∀ v w, form (g v).1 (g w).1 = form v.1 w.1) ∧ (∀ v, IsPt (g v).1 ↔ IsPt v.1) ∧
    ∀ v, ∃ w : vecs R M, g v - v = (2 : ℕ) • w}
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl, fun v => ⟨0, by simp⟩⟩
  mul_mem' := by
    rintro g h ⟨g1, g2, g3, g4⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨fun e he v => ?_, fun v w => (g2 _ _).trans (h2 _ _), fun v => (g3 _).trans (h3 _),
      fun v => ?_⟩
    · have h5 : h ⟨sm e v.1, v.2.sm he⟩ = ⟨sm e (h v).1, (h v).2.sm he⟩ := Subtype.ext (h1 e he v)
      change (g (h _)).1 = sm e (g (h v)).1
      rw [h5]; exact g1 e he (h v)
    · obtain ⟨w, hw⟩ := h4 v
      obtain ⟨w', hw'⟩ := g4 (h v)
      refine ⟨w' + w, ?_⟩
      change g (h v) - v = _
      rw [smul_add, ← hw, ← hw']; abel
  inv_mem' := by
    rintro g ⟨g1, g2, g3, g4⟩
    have hg : ∀ v, g (g⁻¹ v) = v := fun v => g.apply_symm_apply v
    have hi : ∀ v w, g v = g w → v = w := fun v w h => g.injective h
    refine ⟨fun e he v => ?_, fun v w => ?_, fun v => ?_, fun v => ?_⟩
    · have : g⁻¹ ⟨sm e v.1, v.2.sm he⟩ = ⟨sm e (g⁻¹ v).1, (g⁻¹ v).2.sm he⟩ := by
        apply hi; rw [hg]; apply Subtype.ext; rw [g1 e he, hg]
      rw [this]
    · rw [← g2, hg, hg]
    · rw [← g3, hg]
    · obtain ⟨w, hw⟩ := g4 (g⁻¹ v)
      refine ⟨-w, ?_⟩
      rw [hg] at hw
      rw [smul_neg, ← hw]; abel

theorem reflE_mem (h2 : NoTwo R M) (p : Tr R M) (hp : IsPt p) : reflE h2 p hp ∈ good R M := by
  refine ⟨fun e he v => refl_sm he p v.1, fun v w => form_refl h2 hp v.2 w.2, fun v => ⟨fun h => ?_,
    fun h => refl_isPt h2 hp h⟩, fun v => ?_⟩
  · have := refl_isPt h2 hp h
    rwa [reflE_apply, refl_refl h2 hp v.2] at this
  · refine ⟨⟨sm (form p v.1) p - v.1, (hp.toIsVec.sm (hat_form hp.toIsVec v.2)).sub v.2⟩, ?_⟩
    apply Subtype.ext
    change refl p v.1 - v.1 = (2 : ℕ) • (sm (form p v.1) p - v.1)
    have h3 : sm (2 * form p v.1) p = (2 : ℕ) • sm (form p v.1) p := by
      simp [sm, two_mul, add_mul, two_smul]
    rw [refl, h3, smul_sub, two_smul ℕ v.1]; abel

/-- The congruence subgroups form a descending central series. -/
def cong (m : ℕ) : Subgroup (good R M) where
  carrier := {g | ∀ v, ∃ w : vecs R M, g.1 v - v = (2 ^ (m + 1) : ℕ) • w}
  one_mem' := fun v => ⟨0, by simp⟩
  mul_mem' := by
    intro g h hg hh v
    obtain ⟨w, hw⟩ := hh v
    obtain ⟨w', hw'⟩ := hg (h.1 v)
    refine ⟨w' + w, ?_⟩
    change g.1 (h.1 v) - v = _
    rw [smul_add, ← hw, ← hw']; abel
  inv_mem' := by
    intro g hg v
    obtain ⟨w, hw⟩ := hg (g.1⁻¹ v)
    have h1 : g.1 (g.1⁻¹ v) = v := g.1.apply_symm_apply v
    refine ⟨-w, ?_⟩
    rw [h1] at hw
    change g.1⁻¹ v - v = _
    rw [smul_neg, ← hw]; abel

theorem lcs_le_cong (m : ℕ) : (⊤ : Subgroup (good R M)).lowerCentralSeries m ≤ cong m := by
  refine Subgroup.descending_central_series_ge_lower _ ⟨?_, ?_⟩ m
  · rw [eq_top_iff]; intro g _ v; simpa using g.2.2.2.2 v
  · intro g m hg h v
    -- `[g, h] v - v` in terms of `u = g⁻¹ h⁻¹ v`
    set u := g.1⁻¹ (h.1⁻¹ v) with hu
    have h1 : h.1 (g.1 u) = v := by
      rw [hu]
      have e1 : g.1 (g.1⁻¹ (h.1⁻¹ v)) = h.1⁻¹ v := g.1.apply_symm_apply _
      rw [e1]; exact h.1.apply_symm_apply v
    obtain ⟨a, ha⟩ := h.2.2.2.2 u
    obtain ⟨b, hb⟩ := hg u
    obtain ⟨a', ha'⟩ := hg a
    obtain ⟨b', hb'⟩ := h.2.2.2.2 b
    refine ⟨a' - b', ?_⟩
    have h3 : g.1 (h.1 u) = u + (2 ^ (m + 1) : ℕ) • b + (2 : ℕ) • (a + (2 ^ (m + 1) : ℕ) • a') := by
      rw [eq_add_of_sub_eq ha, map_add, map_nsmul, eq_add_of_sub_eq ha', eq_add_of_sub_eq hb]
      simp only [smul_add]; abel
    have h4 : h.1 (g.1 u) = u + (2 : ℕ) • a + (2 ^ (m + 1) : ℕ) • (b + (2 : ℕ) • b') := by
      rw [eq_add_of_sub_eq hb, map_add, map_nsmul, eq_add_of_sub_eq hb', eq_add_of_sub_eq ha]
      simp only [smul_add]; abel
    change g.1 (h.1 u) - v = _
    rw [h3, ← h1, h4]
    simp only [smul_add, smul_sub, smul_smul, ← pow_succ, ← pow_succ']
    abel

/-! ### Colourings by a group -/

/-- The change of a sequence in a group by a letter; these are the relations of the link group. -/
def grpAct {Γ : Type*} [Group Γ] (i : ℕ) (e : ℤˣ) (g : ℕ → Γ) : ℕ → Γ := fun m =>
  if m = i then (if e = 1 then g (i + 1) else g i * g (i + 1) * (g i)⁻¹)
  else if m = i + 1 then (if e = 1 then (g (i + 1))⁻¹ * g i * g (i + 1) else g i)
  else g m

/-- The reflection in a reflected point. -/
theorem refl_refl_conj (h2 : NoTwo R M) {p q v : Tr R M} (hp : IsPt p) (hq : IsPt q) (hv : IsVec v) :
    refl (refl p q) v = refl p (refl q (refl p v)) := by
  have h1 := refl_conj (g := refl p) (refl_sub p) (fun _ v he => refl_sm he p v)
    (fun _ _ hv hw => form_refl h2 hp hv hw) hq.toIsVec (hp.toIsVec.refl hv)
  rw [refl_refl h2 hp hv] at h1
  exact h1.symm

section compat

variable {Γ F : Type*} [Group Γ] [Group F] (φ : F →* Γ) (f : F →* good R M)

/-- `Q` belongs to `g` up to the `m`-th term of the lower central series. -/
def Compat (m : ℕ) (g : ℕ → Γ) (Q : ℕ → Tr R M) : Prop := ∀ i, IsPt (Q i) ∧ ∃ U : F,
  (QuotientGroup.mk (φ U) : Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries m) = QuotientGroup.mk (g i) ∧
    ∀ v : vecs R M, ((f U).1 v).1 = refl (Q i) v.1

variable {φ f}

theorem Compat.conj (h2 : NoTwo R M) {m : ℕ} {g : ℕ → Γ} {Q : ℕ → Tr R M} (h : Compat φ f m g Q)
    (i j : ℕ) : ∃ U U' : F,
      (QuotientGroup.mk (φ U) : Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries m) =
        QuotientGroup.mk ((g i)⁻¹ * g j * g i) ∧
      (QuotientGroup.mk (φ U') : Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries m) =
        QuotientGroup.mk (g i * g j * (g i)⁻¹) ∧
      (∀ v : vecs R M, ((f U).1 v).1 = refl (refl (Q i) (Q j)) v.1) ∧
      ∀ v : vecs R M, ((f U').1 v).1 = refl (refl (Q i) (Q j)) v.1 := by
  obtain ⟨hi, A, hA, hA'⟩ := h i
  obtain ⟨hj, B, hB, hB'⟩ := h j
  have hAi : ∀ v : vecs R M, ((f A⁻¹).1 v).1 = refl (Q i) v.1 := by
    intro v
    have h1 : f A⁻¹ = (f A)⁻¹ := map_inv f A
    have h3 : (f A).1 ((f A⁻¹).1 v) = v := by rw [h1]; exact (f A).1.apply_symm_apply v
    have h4 := hA' ((f A⁻¹).1 v)
    rw [h3] at h4
    rw [h4, refl_refl h2 hi ((f A⁻¹).1 v).2]
  refine ⟨A⁻¹ * B * A, A * B * A⁻¹, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA, hB]
  · simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA, hB]
  · have : (f (A⁻¹ * B * A)).1 v = (f A⁻¹).1 ((f B).1 ((f A).1 v)) := by
      rw [map_mul, map_mul]; rfl
    rw [this, hAi, hB', hA', refl_refl_conj h2 hi hj v.2]
  · have : (f (A * B * A⁻¹)).1 v = (f A).1 ((f B).1 ((f A⁻¹).1 v)) := by
      rw [map_mul, map_mul]; rfl
    rw [this, hA', hB', hAi, refl_refl_conj h2 hi hj v.2]

theorem Compat.letter (h2 : NoTwo R M) {m : ℕ} {g : ℕ → Γ} {Q : ℕ → Tr R M} (h : Compat φ f m g Q)
    (i : ℕ) (e : ℤˣ) : Compat φ f m (grpAct i e g) (colAct i e Q) := by
  intro l
  obtain ⟨U, _, hU, _, hU', _⟩ := h.conj h2 (i + 1) i
  obtain ⟨_, W, _, hW, _, hW'⟩ := h.conj h2 i (i + 1)
  simp only [grpAct, colAct]
  split_ifs
  · exact h _
  · exact ⟨refl_isPt h2 (h _).1 (h _).1, W, hW, hW'⟩
  · exact ⟨refl_isPt h2 (h _).1 (h _).1, U, hU, hU'⟩
  · exact h _
  · exact h _

/-- Two points that belong to the same element agree modulo `2 ^ m`. -/
theorem Compat.unique (h2 : NoTwo R M)
    (hinj : ∀ m, ∀ U U' : F, (QuotientGroup.mk (φ U) : Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries m) =
      QuotientGroup.mk (φ U') → U⁻¹ * U' ∈ (⊤ : Subgroup F).lowerCentralSeries m)
    {m : ℕ} {g g' : ℕ → Γ} {Q Q' : ℕ → Tr R M} (h : Compat φ f m g Q) (h' : Compat φ f m g' Q')
    {i j : ℕ} (hij : g i = g' j) : Ct m (Q i) (Q' j) := by
  obtain ⟨hi, U, hU, hU'⟩ := h i
  obtain ⟨hj, W, hW, hW'⟩ := h' j
  refine point_of_refl h2 hi hj fun v hv => ?_
  have h1 := hinj m U W (by rw [hU, hW, hij])
  have h3 : f (U⁻¹ * W) ∈ cong (R := R) (M := M) m :=
    lcs_le_cong m (Subgroup.lowerCentralSeries.map f m ⟨_, h1, rfl⟩)
  obtain ⟨w, hw⟩ := h3 ⟨v, hv⟩
  have h4 : (f U).1 ((f (U⁻¹ * W)).1 ⟨v, hv⟩) = (f W).1 ⟨v, hv⟩ := by
    have h5 : f U * f (U⁻¹ * W) = f W := by rw [← map_mul, mul_inv_cancel_left]
    rw [← h5]; rfl
  rw [eq_add_of_sub_eq hw, map_add, map_nsmul] at h4
  have h6 := congrArg Subtype.val h4
  change (2 ^ (m + 1) : ℕ) • ((f U).1 w).1 + ((f U).1 ⟨v, hv⟩).1 = ((f W).1 ⟨v, hv⟩).1 at h6
  simp only [hU', hW'] at h6
  refine Ct.symm ?_
  rw [← h6]
  have h7 : ∀ a b : ExteriorAlgebra R M, Cg (m + 1) ((2 ^ (m + 1) : ℕ) • a + b) b := fun a b =>
    ⟨a, by rw [add_sub_cancel_right, nsmul_eq_mul]; push_cast; rfl⟩
  exact ⟨h7 _ _, h7 _ _, h7 _ _⟩

end compat

end Super

open Super TauCeti TauCeti.KnotTheory

/-- The effect of a braid word on a sequence in a group. -/
def grpWord {Γ : Type*} [Group Γ] {n : ℕ} : (ℕ → Γ) → BraidWord (n + 1) → ℕ → Γ
  | g, [] => g
  | g, l :: w => grpWord (grpAct (l.1 : ℕ) l.2 g) w

theorem colWord_ct {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n m : ℕ}
    (w : BraidWord (n + 1)) : ∀ {Q Q' : ℕ → Tr R M}, (∀ i, Ct m (Q i) (Q' i)) →
      ∀ i, Ct m (colWord Q w i) (colWord Q' w i) := by
  induction w with
  | nil => exact fun h => h
  | cons l w ih =>
    intro Q Q' h
    refine ih fun i => ?_
    simp only [colAct]
    split_ifs
    · exact h _
    · exact (h _).reflect (h _)
    · exact (h _).reflect (h _)
    · exact h _
    · exact h _

/-- The condition (M) of the paper for a homomorphism from a free group: it is an isomorphism modulo every
term of the lower central series. -/
def CondM {Γ F : Type*} [Group Γ] [Group F] (φ : F →* Γ) : Prop :=
  ∀ m, Function.Bijective (QuotientGroup.map ((⊤ : Subgroup F).lowerCentralSeries m)
    ((⊤ : Subgroup Γ).lowerCentralSeries m) φ
    (Subgroup.map_le_iff_le_comap.1 (Subgroup.lowerCentralSeries.map φ m)))

/-- **Lemma 4, algebraic form.** The Grassmann algebra has no 2-torsion and is complete and separated for the
powers of 2. Then every choice of points at the chosen places extends to a colouring of the closed braid. -/
theorem exists_colouring {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (h2 : NoTwo R M)
    (hsep : ∀ b : ExteriorAlgebra R M, (∀ m, Cg m b 0) → b = 0)
    (hcomp : ∀ s : ℕ → ExteriorAlgebra R M, (∀ m, Cg m (s (m + 1)) (s m)) → ∃ b, ∀ m, Cg m b (s m))
    {Γ ι : Type*} [Group Γ] {n : ℕ} (w : BraidWord (n + 1)) {x : ℕ → Γ} (hx : grpWord x w = x)
    {idx : ι → ℕ} (hM : CondM (FreeGroup.lift fun j => x (idx j)))
    (hconj : ∀ i, ∃ j, IsConj (x (idx j)) (x i)) {P : ι → Tr R M} (hP : ∀ j, IsPt (P j)) :
    ∃ Q : ℕ → Tr R M, (∀ i, IsPt (Q i)) ∧ colWord Q w = Q ∧ ∀ j, Q (idx j) = P j := by
  set φ := FreeGroup.lift fun j => x (idx j) with hφ
  let f : FreeGroup ι →* good R M := FreeGroup.lift fun j => ⟨reflE h2 (P j) (hP j), reflE_mem h2 _ _⟩
  have hsurj : ∀ m (g : Γ), ∃ U, (QuotientGroup.mk (φ U) :
      Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries m) = QuotientGroup.mk g := by
    intro m g
    obtain ⟨U, hU⟩ := (hM m).2 (QuotientGroup.mk g)
    obtain ⟨U, rfl⟩ := QuotientGroup.mk_surjective U
    exact ⟨U, hU⟩
  have hinj : ∀ m, ∀ U U' : FreeGroup ι, (QuotientGroup.mk (φ U) :
      Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries m) = QuotientGroup.mk (φ U') →
        U⁻¹ * U' ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries m := fun m U U' h =>
    QuotientGroup.eq.1 ((hM m).1 h)
  have hfj : ∀ (j : ι) (v : vecs R M), ((f (FreeGroup.of j)).1 v).1 = refl (P j) v.1 := by
    intro j v
    have : f (FreeGroup.of j) = ⟨reflE h2 (P j) (hP j), reflE_mem h2 _ _⟩ := FreeGroup.lift_apply_of
    rw [this]; rfl
  -- approximate colourings
  have happ : ∀ m, ∃ Q : ℕ → Tr R M, Compat φ f m x Q := by
    intro m
    have : ∀ i, ∃ q : Tr R M, IsPt q ∧ ∃ U : FreeGroup ι, (QuotientGroup.mk (φ U) :
        Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries m) = QuotientGroup.mk (x i) ∧
          ∀ v : vecs R M, ((f U).1 v).1 = refl q v.1 := by
      intro i
      obtain ⟨j, hj⟩ := hconj i
      obtain ⟨y, hy⟩ := isConj_iff.1 hj
      obtain ⟨Y, hY⟩ := hsurj m y
      have hg := (f Y).2
      let pj : vecs R M := ⟨P j, (hP j).toIsVec⟩
      refine ⟨((f Y).1 pj).1, (hg.2.2.1 pj).2 (hP j), Y * FreeGroup.of j * Y⁻¹, ?_, fun v => ?_⟩
      · rw [← hy]
        have h1 : φ (FreeGroup.of j) = x (idx j) := FreeGroup.lift_apply_of
        simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hY, h1]
      · have h1 : (f (Y * FreeGroup.of j * Y⁻¹)).1 v =
            (f Y).1 ((f (FreeGroup.of j)).1 ((f Y⁻¹).1 v)) := by rw [map_mul, map_mul]; rfl
        set u := (f Y⁻¹).1 v with hu
        have h3 : (f Y).1 u = v := by
          rw [hu, map_inv]; exact (f Y).1.apply_symm_apply v
        have h4 : (f (FreeGroup.of j)).1 u =
            (⟨sm (2 * form (P j) u.1) (P j), (hP j).toIsVec.sm (hat_two_form (hP j).toIsVec u.2)⟩ :
              vecs R M) - u := Subtype.ext (hfj j u)
        rw [h1, h4, map_sub, h3]
        change ((f Y).1 _).1 - v.1 = _
        rw [hg.1 _ (hat_two_form (hP j).toIsVec u.2) pj, Super.refl, ← h3, hg.2.1 pj u]
    choose q hq using this
    exact ⟨q, hq⟩
  choose Q hQ using happ
  -- they converge
  have hstep : ∀ m i, Ct m (Q (m + 1) i) (Q m i) := by
    intro m i
    have h1 : Compat φ f m x (Q (m + 1)) := fun i => by
      obtain ⟨h3, U, hU, hU'⟩ := hQ (m + 1) i
      refine ⟨h3, U, ?_, hU'⟩
      exact QuotientGroup.eq.2 (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ m)
        (QuotientGroup.eq.1 hU))
    exact h1.unique h2 hinj (hQ m) rfl
  have hlim : ∀ i, ∃ q : Tr R M, ∀ m, Ct m q (Q m i) := by
    intro i
    obtain ⟨a, ha⟩ := hcomp (fun m => (Q m i).1) fun m => (hstep m i).1
    obtain ⟨b, hb⟩ := hcomp (fun m => (Q m i).2.1) fun m => (hstep m i).2.1
    obtain ⟨c, hc⟩ := hcomp (fun m => (Q m i).2.2) fun m => (hstep m i).2.2
    exact ⟨(a, b, c), fun m => ⟨ha m, hb m, hc m⟩⟩
  choose q hq using hlim
  have hsep' : ∀ a b : ExteriorAlgebra R M, (∀ m, Cg m a b) → a = b := fun a b h =>
    sub_eq_zero.1 (hsep _ fun m => by
      obtain ⟨e, he⟩ := h m; exact ⟨e, by rw [sub_zero, he]⟩)
  have hsept : ∀ a b : Tr R M, (∀ m, Ct m a b) → a = b := fun a b h =>
    Prod.ext (hsep' _ _ fun m => (h m).1) (Prod.ext (hsep' _ _ fun m => (h m).2.1)
      (hsep' _ _ fun m => (h m).2.2))
  have hneg : ∀ {m : ℕ} {a b : ExteriorAlgebra R M}, Cg m a b → Cg m (-a) (-b) := fun {m a b} h => by
    have := (Cg.refl m 0).sub h; rwa [zero_sub, zero_sub] at this
  refine ⟨q, fun i => ⟨⟨hsep' _ _ fun m => ?_, hsep' _ _ fun m => ?_, hsep' _ _ fun m => ?_⟩,
    hsep' _ _ fun m => ?_⟩, funext fun i => hsept _ _ fun m => ?_, fun j => hsept _ _ fun m => ?_⟩
  · have h1 := (hq i m).1.hat
    rw [(hQ m i).1.e] at h1; exact h1.trans (hq i m).1.symm
  · have h1 := (hq i m).2.1.hat
    rw [(hQ m i).1.o1] at h1; exact h1.trans (hneg (hq i m).2.1.symm)
  · have h1 := (hq i m).2.2.hat
    rw [(hQ m i).1.o2] at h1; exact h1.trans (hneg (hq i m).2.2.symm)
  · have h1 := (hq i m).1
    rw [(hQ m i).1.pt] at h1
    exact h1.trans ((Cg.refl m 1).sub ((hq i m).2.1.mul (hq i m).2.2)).symm
  · -- the equations of the closed braid hold modulo `2 ^ m`
    have h1 : ∀ (w : BraidWord (n + 1)) (g : ℕ → Γ) (Q : ℕ → Tr R M), Compat φ f m g Q →
        Compat φ f m (grpWord g w) (colWord Q w) := by
      intro w
      induction w with
      | nil => exact fun g Q h => h
      | cons l w ih => exact fun g Q h => ih _ _ (h.letter h2 _ _)
    have h3 := h1 w x (Q m) (hQ m)
    rw [hx] at h3
    exact (colWord_ct w (fun i => hq i m) i).trans
      ((h3.unique h2 hinj (hQ m) rfl).trans (hq i m).symm)
  · -- the values at the chosen places
    have h1 : Compat φ f m (fun _ => x (idx j)) fun _ => P j := fun _ =>
      ⟨hP j, FreeGroup.of j, by rw [hφ, FreeGroup.lift_apply_of], hfj j⟩
    exact (hq (idx j) m).trans ((hQ m).unique (i := idx j) (j := 0) h2 hinj h1 rfl)

end JonesFitting
