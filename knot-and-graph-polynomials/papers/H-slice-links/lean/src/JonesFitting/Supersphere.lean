import JonesFitting.Word

/-!
# The supersphere and its point reflections

`Λ` is the exterior algebra of a module; `hat` is its parity automorphism. A triple `(u, ξ, η)` with `u` even and
`ξ`, `η` odd is a vector of the space `V`; `form` is the symmetric form `u u' + ξ η' - η ξ'`. A point of the
supersphere is a triple `(1 - ξ η, ξ, η)`. `refl p` is the reflection `v ↦ 2 (p, v) p - v`.
-/

open ExteriorAlgebra

namespace JonesFitting

namespace Super

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Triples of elements of the Grassmann algebra. -/
abbrev Tr (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :=
  ExteriorAlgebra R M × ExteriorAlgebra R M × ExteriorAlgebra R M

/-- The vectors: the first entry is even, the others are odd. -/
structure IsVec (p : Tr R M) : Prop where
  e : hat p.1 = p.1
  o1 : hat p.2.1 = -p.2.1
  o2 : hat p.2.2 = -p.2.2

/-- The points of the supersphere. -/
structure IsPt (p : Tr R M) : Prop extends IsVec p where
  pt : p.1 = 1 - p.2.1 * p.2.2

/-- The form. -/
def form (p q : Tr R M) : ExteriorAlgebra R M := p.1 * q.1 + p.2.1 * q.2.2 - p.2.2 * q.2.1

/-- Multiplication of a triple by a scalar from the left. -/
def sm (c : ExteriorAlgebra R M) (p : Tr R M) : Tr R M := (c * p.1, c * p.2.1, c * p.2.2)

/-- The point reflection. -/
def refl (p v : Tr R M) : Tr R M := sm (2 * form p v) p - v

variable (R M) in
/-- There is no 2-torsion. -/
def NoTwo : Prop := ∀ b : ExteriorAlgebra R M, 2 * b = 0 → b = 0

theorem odd_sq (h2 : NoTwo R M) {o : ExteriorAlgebra R M} (ho : hat o = -o) : o * o = 0 := by
  have h := odd_anticomm ho ho
  refine h2 _ ?_
  rw [two_mul]; nth_rewrite 1 [h]; simp

variable {p q v w : Tr R M}

theorem hat_form (hp : IsVec p) (hq : IsVec q) : hat (form p q) = form p q := by
  simp [form, hp.e, hp.o1, hp.o2, hq.e, hq.o1, hq.o2]

theorem form_comm (hp : IsVec p) (hq : IsVec q) : form p q = form q p := by
  rw [form, form, even_mul hp.e, odd_anticomm hp.o1 hq.o2, odd_anticomm hp.o2 hq.o1]; abel

theorem form_sub_right (p v w : Tr R M) : form p (v - w) = form p v - form p w := by
  simp only [form, Prod.fst_sub, Prod.snd_sub, mul_sub]; abel

theorem form_sub_left (p v w : Tr R M) : form (v - w) p = form v p - form w p := by
  simp only [form, Prod.fst_sub, Prod.snd_sub, sub_mul]; abel

theorem form_sm_left (c : ExteriorAlgebra R M) (p q : Tr R M) : form (sm c p) q = c * form p q := by
  simp only [form, sm, mul_add, mul_sub, mul_assoc]

theorem form_sm_right {c : ExteriorAlgebra R M} (hc : hat c = c) (p q : Tr R M) :
    form p (sm c q) = c * form p q := by
  simp only [form, sm, mul_add, mul_sub, ← mul_assoc]
  rw [even_mul hc p.1, even_mul hc p.2.1, even_mul hc p.2.2]

theorem hat_two_form (hp : IsVec p) (hv : IsVec v) : hat (2 * form p v) = 2 * form p v := by
  rw [map_mul, hat_form hp hv, map_ofNat]

theorem IsVec.sm {c : ExteriorAlgebra R M} (hc : hat c = c) (hp : IsVec p) : IsVec (sm c p) :=
  ⟨by simp [Super.sm, hc, hp.e], by simp [Super.sm, hc, hp.o1], by simp [Super.sm, hc, hp.o2]⟩

theorem IsVec.sub (hp : IsVec p) (hq : IsVec q) : IsVec (p - q) :=
  ⟨by simp [hp.e, hq.e], by simp [hp.o1, hq.o1]; abel, by simp [hp.o2, hq.o2]; abel⟩

theorem IsVec.refl (hp : IsVec p) (hv : IsVec v) : IsVec (refl p v) :=
  (hp.sm (hat_two_form hp hv)).sub hv

/-- A point of the supersphere has length one. -/
theorem form_self (h2 : NoTwo R M) (hp : IsPt p) : form p p = 1 := by
  have h1 := odd_sq h2 hp.o1
  have h3 := odd_anticomm hp.o2 hp.o1
  have h4 : p.2.1 * p.2.2 * (p.2.1 * p.2.2) = 0 := by
    rw [mul_assoc, ← mul_assoc p.2.2, h3, neg_mul, mul_neg, mul_assoc, ← mul_assoc, h1, zero_mul,
      neg_zero]
  rw [form, h3, hp.pt]
  simp only [sub_mul, mul_sub, one_mul, mul_one, h4]; abel

theorem sm_sub (c : ExteriorAlgebra R M) (p q : Tr R M) : sm c (p - q) = sm c p - sm c q := by
  simp [sm, mul_sub]

/-- The reflection fixes its point. -/
theorem refl_self (h2 : NoTwo R M) (hp : IsPt p) : refl p p = p := by
  rw [refl, form_self h2 hp, mul_one]
  simp only [sm, two_mul]
  ext <;> simp

/-- The reflection is an involution. -/
theorem refl_refl (h2 : NoTwo R M) (hp : IsPt p) (hv : IsVec v) : refl p (refl p v) = v := by
  have h1 : form p (refl p v) = form p v := by
    rw [refl, form_sub_right, form_sm_right (hat_two_form hp.toIsVec hv), form_self h2 hp]
    noncomm_ring
  rw [refl, h1, refl]; abel

/-- The reflection preserves the form. -/
theorem form_refl (h2 : NoTwo R M) (hp : IsPt p) (hv : IsVec v) (hw : IsVec w) :
    form (refl p v) (refl p w) = form v w := by
  have hp' := hp.toIsVec
  rw [refl, refl, form_sub_left, form_sub_right, form_sub_right, form_sm_left, form_sm_left,
    form_sm_right (hat_two_form hp' hw), form_sm_right (hat_two_form hp' hw), form_self h2 hp,
    form_comm hv hp']
  have hc := even_mul (hat_form hp' hw) (form p v)
  simp only [mul_one, mul_assoc, hc]
  noncomm_ring

/-- A map that is additive, linear over the even elements and preserves the form conjugates the
reflection in `p` to the reflection in the image of `p`. -/
theorem refl_conj {g : Tr R M → Tr R M} (hsub : ∀ v w, g (v - w) = g v - g w)
    (hsm : ∀ c v, hat c = c → g (sm c v) = sm c (g v))
    (hform : ∀ v w, IsVec v → IsVec w → form (g v) (g w) = form v w) (hp : IsVec p) (hv : IsVec v) :
    g (refl p v) = refl (g p) (g v) := by
  rw [refl, hsub, hsm _ _ (hat_two_form hp hv), refl, hform _ _ hp hv]

/-- **A reflection determines its point**, if there is no 2-torsion. -/
theorem refl_injective (h2 : NoTwo R M) (hp : IsPt p) (hq : IsPt q)
    (h : ∀ v, IsVec v → refl p v = refl q v) : p = q := by
  have h1 : refl p q = q := by rw [h q hq.toIsVec, refl_self h2 hq]
  set c := form p q with hc
  have hce : hat c = c := hat_form hp.toIsVec hq.toIsVec
  have h3 : q = sm c p := by
    have h4 : sm (2 * c) p = q + q := by rw [refl] at h1; exact sub_eq_iff_eq_add.1 h1
    have h5 : ∀ a b : ExteriorAlgebra R M, 2 * c * a = b + b → b = c * a := by
      intro a b hab
      have := h2 (b - c * a) (by rw [mul_sub, ← mul_assoc, hab, two_mul, sub_self])
      exact sub_eq_zero.1 this
    refine Prod.ext (h5 _ _ (congrArg Prod.fst h4)) (Prod.ext
      (h5 _ _ (congrArg (fun x => x.2.1) h4)) (h5 _ _ (congrArg (fun x => x.2.2) h4)))
  have h6 : c * c = 1 := by
    have h7 := form_self h2 hq
    rw [h3, form_sm_left, form_sm_right hce, form_self h2 hp, mul_one] at h7
    exact h7
  -- compare the first entries: `(c - 1) (1 - ξ η) = 0`, and `1 - ξ η` is invertible
  set a := p.2.1 * p.2.2 with ha
  have haa : a * a = 0 := by
    rw [ha, mul_assoc, ← mul_assoc p.2.2, odd_anticomm hp.o2 hp.o1, neg_mul, mul_neg, mul_assoc,
      ← mul_assoc, odd_sq h2 hp.o1, zero_mul, neg_zero]
  have h8 : q.2.1 * q.2.2 = a := by
    rw [h3]
    change c * p.2.1 * (c * p.2.2) = a
    rw [mul_assoc, ← mul_assoc p.2.1, ← even_mul hce p.2.1, mul_assoc, ← mul_assoc, h6, one_mul]
  have h9 : c * (1 - a) = 1 - a := by
    have h10 := hq.pt
    rw [h8, h3] at h10
    change c * p.1 = 1 - a at h10
    rwa [hp.pt] at h10
  have h11 : c = 1 := by
    have h12 : (1 - a) * (1 + a) = 1 := by
      rw [sub_mul, mul_add, mul_add, haa]; simp
    calc c = c * ((1 - a) * (1 + a)) := by rw [h12, mul_one]
      _ = 1 := by rw [← mul_assoc, h9, h12]
  rw [h3, h11]; simp [sm]

/-! ### The change of variables of Lemma 3

`toPt (A, C)` is the point `(1 - C A, C, A)`. The point `p_i` of the paper is `T_1 ⋯ T_{i-1} (toPt (A_i, C_i))`, where
`T_j` is the isometry `shear (A_j, C_j)`. This closed formula replaces the induction over the braid relations. -/

/-- The point with the coordinates `(A, C)`. -/
def toPt (y : ExteriorAlgebra R M × ExteriorAlgebra R M) : Tr R M := (1 - y.2 * y.1, y.2, y.1)

/-- The isometry that belongs to a pair of odd elements `(A, C)`. -/
def shear (y : ExteriorAlgebra R M × ExteriorAlgebra R M) (v : Tr R M) : Tr R M :=
  (v.1 + 2 * (y.1 * v.2.1), v.2.1 - y.1 * (y.2 * v.2.1),
    2 * (y.1 * v.1) + v.2.2 + y.1 * (y.2 * v.2.2))

/-- The inverse of `shear`. -/
def unshear (y : ExteriorAlgebra R M × ExteriorAlgebra R M) (v : Tr R M) : Tr R M :=
  (v.1 - 2 * (y.1 * v.2.1), v.2.1 + y.1 * (y.2 * v.2.1),
    v.2.2 - y.1 * (y.2 * v.2.2) - 2 * (y.1 * v.1))

/-- Four odd elements. -/
structure Odd4 (a b c d : ExteriorAlgebra R M) : Prop where
  a : hat a = -a
  b : hat b = -b
  c : hat c = -c
  d : hat d = -d

macro "sort4 " h:term ", " h2:term : tactic => `(tactic| (
  have ba := odd_anticomm ($h).b ($h).a; have ca := odd_anticomm ($h).c ($h).a
  have da := odd_anticomm ($h).d ($h).a; have cb := odd_anticomm ($h).c ($h).b
  have db := odd_anticomm ($h).d ($h).b; have dc := odd_anticomm ($h).d ($h).c
  have aa := odd_sq $h2 ($h).a; have bb := odd_sq $h2 ($h).b
  have cc := odd_sq $h2 ($h).c; have dd := odd_sq $h2 ($h).d
  have ba' := fun z => congrArg (· * z) ba; have ca' := fun z => congrArg (· * z) ca
  have da' := fun z => congrArg (· * z) da; have cb' := fun z => congrArg (· * z) cb
  have db' := fun z => congrArg (· * z) db; have dc' := fun z => congrArg (· * z) dc
  have aa' := fun z => congrArg (· * z) aa; have bb' := fun z => congrArg (· * z) bb
  have cc' := fun z => congrArg (· * z) cc; have dd' := fun z => congrArg (· * z) dd
  simp only [mul_assoc, neg_mul, zero_mul] at ba' ca' da' cb' db' dc' aa' bb' cc' dd'
  simp only [two_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, neg_mul, mul_neg, mul_one, one_mul,
    neg_neg, mul_zero, zero_mul, sub_zero, zero_sub, neg_zero, add_zero, zero_add, neg_add, neg_sub,
    ba, ca, da, cb, db, dc, aa, bb, cc, dd, ba', ca', da', cb', db', dc', aa', bb', cc', dd']))

theorem isPt_toPt {y : ExteriorAlgebra R M × ExteriorAlgebra R M} (h1 : hat y.1 = -y.1)
    (h2 : hat y.2 = -y.2) : IsPt (toPt y) :=
  ⟨⟨by simp [toPt, h1, h2], h2, h1⟩, rfl⟩

theorem toPt_of_isPt (hp : IsPt p) : toPt (p.2.2, p.2.1) = p :=
  Prod.ext hp.pt.symm rfl

section identities

variable {a b c d : ExteriorAlgebra R M}

theorem unshear_shear (h2 : NoTwo R M) (ha : hat a = -a) (hb : hat b = -b) (v : Tr R M) :
    unshear (a, b) (shear (a, b) v) = v ∧ shear (a, b) (unshear (a, b) v) = v := by
  have h : Odd4 a b (0 : ExteriorAlgebra R M) 0 := ⟨ha, hb, by simp, by simp⟩
  obtain ⟨u, ξ, η⟩ := v
  constructor <;>
  · simp only [shear, unshear]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> sort4 h, h2 <;> abel

theorem shear_isPt (h2 : NoTwo R M) (h : Odd4 a b c d) :
    IsPt (shear (a, b) (toPt (c, d))) ∧ IsPt (unshear (a, b) (toPt (c, d))) := by
  constructor <;> refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [shear, unshear, toPt, map_add, map_sub, map_mul, map_one, map_ofNat, h.a, h.b, h.c, h.d] <;>
    sort4 h, h2 <;> abel

theorem shear_sub (y : ExteriorAlgebra R M × ExteriorAlgebra R M) (v w : Tr R M) :
    shear y (v - w) = shear y v - shear y w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [shear, Prod.fst_sub, Prod.snd_sub, mul_sub] <;> abel

theorem shear_sm {e : ExteriorAlgebra R M} (he : hat e = e) (y : ExteriorAlgebra R M × ExteriorAlgebra R M)
    (v : Tr R M) : shear y (sm e v) = sm e (shear y v) := by
  have h1 : ∀ x z : ExteriorAlgebra R M, x * (e * z) = e * (x * z) := fun x z => by
    rw [← mul_assoc, ← even_mul he, mul_assoc]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [shear, sm, h1, mul_add, mul_sub]

theorem shear_isVec (ha : hat a = -a) (hb : hat b = -b) (hv : IsVec v) : IsVec (shear (a, b) v) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [shear, map_add, map_sub, map_mul, map_ofNat, ha, hb, hv.e, hv.o1, hv.o2, neg_mul, mul_neg,
      neg_neg] <;> abel

theorem form_shear (h2 : NoTwo R M) (ha : hat a = -a) (hb : hat b = -b) (hv : IsVec v) (hw : IsVec w) :
    form (shear (a, b) v) (shear (a, b) w) = form v w := by
  obtain ⟨u, ξ, η⟩ := v
  obtain ⟨u', ξ', η'⟩ := w
  have h : Odd4 a b ξ η := ⟨ha, hb, hv.o1, hv.o2⟩
  have hu : ∀ z, u * z = z * u := even_mul hv.e
  have e1 : ∀ z, u * (a * z) = a * (u * z) := fun z => by rw [← mul_assoc, hu a, mul_assoc]
  have e2 : ∀ z, u * (b * z) = b * (u * z) := fun z => by rw [← mul_assoc, hu b, mul_assoc]
  have aa : ∀ z, a * (a * z) = 0 := fun z => by rw [← mul_assoc, odd_sq h2 ha, zero_mul]
  have bb : ∀ z, b * (b * z) = 0 := fun z => by rw [← mul_assoc, odd_sq h2 hb, zero_mul]
  simp only [form, shear]
  sort4 h, h2
  simp only [e1, e2, mul_add, mul_sub, mul_neg, aa, bb, mul_zero, neg_zero, add_zero, zero_add, sub_zero]
  abel

/-- The four odd values at two neighbouring places after a positive letter. -/
def posImg (a b c d : ExteriorAlgebra R M) : (ExteriorAlgebra R M × ExteriorAlgebra R M) ×
    (ExteriorAlgebra R M × ExteriorAlgebra R M) :=
  ((2 * a + b - a * (b * c) + 2 * (a * (b * d)), d - a * (c * d)),
    (-a - a * (b * d), -c + 2 * d - 2 * (a * (c * d)) - b * (c * d)))

/-- The four odd values at two neighbouring places after a negative letter. -/
def negImg (a b c d : ExteriorAlgebra R M) : (ExteriorAlgebra R M × ExteriorAlgebra R M) ×
    (ExteriorAlgebra R M × ExteriorAlgebra R M) :=
  ((-b - a * (b * c), 2 * c - d - a * (c * d) - 2 * (b * (c * d))),
    (a + 2 * b + 2 * (a * (b * c)) - a * (b * d), c - b * (c * d)))

/-- **The finite identities of Lemma 3 for a positive letter.** Here `(a, c)` are the coordinates at the place
`i` and `(b, d)` those at the place `i + 1`. The second statement is `s_i (p_{i+1}) = ρ_{p_{i+1}} (p_i)`. -/
theorem pos_identities (h2 : NoTwo R M) (h : Odd4 a b c d) :
    toPt (posImg a b c d).1 = shear (a, c) (toPt (b, d)) ∧
    shear (posImg a b c d).1 (toPt (posImg a b c d).2) =
      refl (shear (a, c) (toPt (b, d))) (toPt (a, c)) ∧
    ∀ v, shear (posImg a b c d).1 (shear (posImg a b c d).2 v) = shear (a, c) (shear (b, d) v) := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [posImg, toPt, shear] <;> sort4 h, h2 <;> abel
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [posImg, toPt, shear, refl, sm, form, Prod.fst_sub, Prod.snd_sub] <;> sort4 h, h2 <;>
      first | abel1 | (rw [← one_add_one_eq_two]; abel1)
  · obtain ⟨u, ξ, η⟩ := v
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [posImg, shear] <;> sort4 h, h2 <;> abel

/-- The finite identities for a negative letter. -/
theorem neg_identities (h2 : NoTwo R M) (h : Odd4 a b c d) :
    shear (negImg a b c d).1 (toPt (negImg a b c d).2) = toPt (a, c) ∧
    toPt (negImg a b c d).1 = refl (toPt (a, c)) (shear (a, c) (toPt (b, d))) ∧
    ∀ v, shear (negImg a b c d).1 (shear (negImg a b c d).2 v) = shear (a, c) (shear (b, d) v) := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [negImg, toPt, shear] <;> sort4 h, h2 <;> abel
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [negImg, toPt, shear, refl, sm, form, Prod.fst_sub, Prod.snd_sub] <;> sort4 h, h2 <;>
      first | abel1 | (rw [← one_add_one_eq_two]; abel1)
  · obtain ⟨u, ξ, η⟩ := v
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [negImg, shear] <;> sort4 h, h2 <;> abel

/-- The identity as it is printed in the paper: with `p_1 = (1 - C_1 A_1, C_1, A_1)`, the point `p_2` has the entries
`ξ_2 = C_2 (1 - A_1 C_1)` and `η_2 = (2 A_1 + A_2)(1 + A_1 C_1 - 2 A_1 C_2)`. -/
theorem second_point (h2 : NoTwo R M) (h : Odd4 a b c d) :
    shear (a, c) (toPt (b, d)) =
      (1 - d * (1 - a * c) * ((2 * a + b) * (1 + a * c - 2 * (a * d))), d * (1 - a * c),
        (2 * a + b) * (1 + a * c - 2 * (a * d))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [toPt, shear] <;> sort4 h, h2 <;> abel

end identities

end Super

end JonesFitting
