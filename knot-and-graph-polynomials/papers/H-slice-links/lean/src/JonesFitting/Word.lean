import JonesFitting.Letter

/-!
# A word of crossings

A letter is a triple `(j, k, e)`: a crossing between the places `j` and `k` of sign `e`. `letterImg` is its
substitution on the generators `A i = g (inl i)`, `C i = g (inr i)` of any algebra. The operator of a word
is the product of the operators of its letters. It satisfies the hypotheses of `Fermions.regular`.
-/

open ExteriorAlgebra

namespace JonesFitting

section img

variable {R 𝔸 J : Type*} [CommRing R] [Ring 𝔸] [Algebra R 𝔸] [DecidableEq J]

/-- The substitution of a letter. -/
def letterImg (t u : R) (l : J × J × ℤˣ) (g : J ⊕ J → 𝔸) : J ⊕ J → 𝔸 :=
  let j := l.1
  let k := l.2.1
  let A := fun i => g (Sum.inl i)
  let C := fun i => g (Sum.inr i)
  if l.2.2 = 1 then
    Sum.elim
      (fun i => if i = j then
          (1 - t) • A j - t • A k - A j * (A k * C j) + (1 - u) • (A j * (A k * C k))
        else if i = k then -A j + u • (A j * (A k * C k)) else A i)
      (fun i => if i = j then -(u • C k) + u • (A j * (C j * C k))
        else if i = k then
          -C j + (1 - u) • C k + (u - 1) • (A j * (C j * C k)) - A k * (C j * C k)
        else C i)
  else
    Sum.elim
      (fun i => if i = j then -A k - A j * (A k * C j)
        else if i = k then -(u • A j) + (1 - u) • A k + (1 - u) • (A j * (A k * C j)) +
          u • (A j * (A k * C k)) else A i)
      (fun i => if i = j then (1 - t) • C j - C k + u • (A j * (C j * C k)) +
          (u - 1) • (A k * (C j * C k))
        else if i = k then -(t • C j) - A k * (C j * C k) else C i)

/-- The substitution is natural for ring homomorphisms that respect the two scalars. -/
theorem map_letterImg {R' 𝔹 F : Type*} [CommRing R'] [Ring 𝔹] [Algebra R' 𝔹] [FunLike F 𝔸 𝔹]
    [RingHomClass F 𝔸 𝔹] (f : F) (σ : R →+* R') (hf : ∀ (r : R) a, f (r • a) = σ r • f a)
    (t u : R) (l : J × J × ℤˣ) (g : J ⊕ J → 𝔸) (h : J ⊕ J) :
    f (letterImg t u l g h) = letterImg (σ t) (σ u) l (fun h => f (g h)) h := by
  unfold letterImg
  rcases h with i | i <;> split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
    simp only [hf, map_add, map_sub, map_neg, map_mul, map_one]

/-- The scalars may be replaced by their images in another ring that acts in the same way. -/
theorem letterImg_scalar {R' : Type*} [CommRing R'] [Algebra R' 𝔸] (σ : R →+* R')
    (hf : ∀ (r : R) (a : 𝔸), r • a = σ r • a) (t u : R) (l : J × J × ℤˣ) (g : J ⊕ J → 𝔸) :
    letterImg t u l g = letterImg (σ t) (σ u) l g :=
  funext fun h => map_letterImg (RingHom.id 𝔸) σ hf t u l g h

theorem letterImg_odd (f : 𝔸 →ₐ[R] 𝔸) (t u : R) (l : J × J × ℤˣ) (g : J ⊕ J → 𝔸)
    (hg : ∀ h, f (g h) = -g h) (h : J ⊕ J) :
    f (letterImg t u l g h) = -letterImg t u l g h := by
  rw [map_letterImg f (RingHom.id R) (fun r a => map_smul f r a)]
  simp only [hg, RingHom.id_apply]
  unfold letterImg
  rcases h with i | i <;> split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
    simp only [neg_mul, mul_neg, neg_neg, smul_neg] <;> abel

/-- The action of a word on a family of values, letter by letter. -/
def wordAct (t u : R) : (J ⊕ J → 𝔸) → List (J × J × ℤˣ) → J ⊕ J → 𝔸
  | z, [] => z
  | z, l :: w => wordAct t u (letterImg t u l z) w

/-- The substitution of a word in the free algebra. -/
noncomputable def wordSub (t u : R) : List (J × J × ℤˣ) → Free R J →ₐ[R] Free R J
  | [] => AlgHom.id R _
  | l :: w => (FreeAlgebra.lift R (letterImg t u l (FreeAlgebra.ι R))).comp (wordSub t u w)

theorem lift_letter (t u : R) (l : J × J × ℤˣ) (z : J ⊕ J → 𝔸) (v : Free R J) :
    FreeAlgebra.lift R z (FreeAlgebra.lift R (letterImg t u l (FreeAlgebra.ι R)) v) =
      FreeAlgebra.lift R (letterImg t u l z) v := by
  have : (FreeAlgebra.lift R z).comp (FreeAlgebra.lift R (letterImg t u l (FreeAlgebra.ι R))) =
      FreeAlgebra.lift R (letterImg t u l z) := by
    refine FreeAlgebra.hom_ext (funext fun h => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    rw [map_letterImg _ (RingHom.id R) (fun r a => map_smul _ r a)]
    simp only [FreeAlgebra.lift_ι_apply, RingHom.id_apply]
  exact DFunLike.congr_fun this v

theorem lift_word (t u : R) (w : List (J × J × ℤˣ)) (z : J ⊕ J → 𝔸) (v : Free R J) :
    FreeAlgebra.lift R z (wordSub t u w v) = FreeAlgebra.lift R (wordAct t u z w) v := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => rw [wordSub, AlgHom.comp_apply, lift_letter, ih]; rfl

end img

variable {R E J : Type*} [CommRing R] [Ring E] [Algebra R E] [Fintype J] [DecidableEq J]

theorem epsF_word (t u : R) (w : List (J × J × ℤˣ)) (v : Free R J) :
    wordSub t u w (epsF v) = epsF (wordSub t u w v) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [wordSub, AlgHom.comp_apply, AlgHom.comp_apply, ih]
    have : ((FreeAlgebra.lift R (letterImg t u l (FreeAlgebra.ι R))).comp epsF : Free R J →ₐ[R] _) =
        epsF.comp (FreeAlgebra.lift R (letterImg t u l (FreeAlgebra.ι R))) := by
      refine FreeAlgebra.hom_ext (funext fun h => ?_)
      have := letterImg_odd (epsF (R := R) (J := J)) t u l (FreeAlgebra.ι R)
        (fun h => by simp [epsF]) h
      simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, this]
      simp [epsF]
    exact DFunLike.congr_fun this _

/-! ### The operators -/

/-- The operator of a letter. -/
def opL (α γ : J → E) (t u : R) (l : J × J × ℤˣ) : E :=
  if l.2.2 = 1 then Spos t (α l.1) (α l.2.1) (γ l.1) (γ l.2.1)
  else Sneg u (α l.1) (α l.2.1) (γ l.1) (γ l.2.1)

/-- The operator of a word. -/
def opW (α γ : J → E) (t u : R) (w : List (J × J × ℤˣ)) : E := (w.map (opL α γ t u)).prod

variable {α γ : J → E} {ε : E →ₐ[R] E} {t u : R}

theorem Fermions.four (H : Fermions α γ ε) {j k : J} (h : j ≠ k) :
    Four (α j) (α k) (γ j) (γ k) := by
  have h1 : ∀ i i', i ≠ i' → γ i * α i' = -(α i' * γ i) := fun i i' hi => by
    have := H.ca i i'
    rw [if_neg hi] at this
    exact eq_neg_of_add_eq_zero_left this
  have h2 : ∀ i, γ i * α i = 1 - α i * γ i := fun i => by
    have := H.ca i i
    rw [if_pos rfl] at this
    exact eq_sub_of_add_eq this
  exact ⟨h2 j, h1 j k h, h1 k j h.symm, h2 k, H.aa _ _, H.cc _ _, H.aa0 _, H.aa0 _, H.cc0 _, H.cc0 _⟩

theorem anti_mul {e p q : E} (hp : e * p = -(p * e)) (hq : e * q = -(q * e)) :
    e * (p * q) = p * q * e := by
  rw [← mul_assoc, hp, neg_mul, mul_assoc, hq, mul_neg, neg_neg, mul_assoc]

theorem opL_comm {a b c d e : E} (ha : e * a = -(a * e)) (hb : e * b = -(b * e))
    (hc : e * c = -(c * e)) (hd : e * d = -(d * e)) :
    Spos t a b c d * e = e * Spos t a b c d ∧ Sneg u a b c d * e = e * Sneg u a b c d := by
  have h1 : ∀ r s : R, e * ((a + b) * (r • c + s • d)) = (a + b) * (r • c + s • d) * e := fun r s =>
    anti_mul (by rw [mul_add, add_mul, ha, hb]; abel)
      (by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hc, hd, smul_neg]; abel)
  have h2 : e * (a * (b * (d * c))) = a * (b * (d * c)) * e := by
    have h3 := anti_mul ha hb
    have h4 := anti_mul hd hc
    calc _ = e * (a * b) * (d * c) := by simp only [mul_assoc]
      _ = a * b * (e * (d * c)) := by rw [h3]; simp only [mul_assoc]
      _ = _ := by rw [h4]; simp only [mul_assoc]
  have h5 := h1 t 1
  have h6 := h1 1 u
  rw [one_smul] at h5 h6
  constructor
  · rw [Spos]; simp only [mul_add, add_mul e, mul_sub, sub_mul, add_mul _ _ e, mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm, h2] at h5 ⊢
    rw [h5]
  · rw [Sneg]; simp only [mul_add, mul_sub, sub_mul, add_mul _ _ e, mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm, h2] at h6 ⊢
    rw [h6]

/-- Conjugation by a letter is its substitution. -/
theorem Fermions.conj_letter (H : Fermions α γ ε) (htu : t * u = 1) {l : J × J × ℤˣ}
    (hl : l.1 ≠ l.2.1) (h : J ⊕ J) : opL α γ t u l * gen α γ (1 + t) h =
      letterImg t u l (gen α γ (1 + t)) h * opL α γ t u l := by
  obtain ⟨j, k, e⟩ := l
  have h4 := H.four (show j ≠ k from hl)
  have ha : ∀ i i', α i * α i' = -(α i' * α i) := H.aa
  have hca : ∀ i i', i ≠ i' → γ i * α i' = -(α i' * γ i) := fun i i' hi => (H.four hi).cb
  have hac : ∀ i i', i ≠ i' → α i * γ i' = -(γ i' * α i) := fun i i' hi => by
    rw [hca i' i hi.symm, neg_neg]
  have hoA : ∀ i, i ≠ j → i ≠ k → _ := fun i h1 h2 =>
    opL_comm (t := t) (u := u) (ha i j) (ha i k) (hac i j h1) (hac i k h2)
  have hoC : ∀ i, i ≠ j → i ≠ k → _ := fun i h1 h2 =>
    opL_comm (t := t) (u := u) (hca i j h1) (hca i k h2) (H.cc i j) (H.cc i k)
  unfold opL letterImg
  have hkj : k ≠ j := Ne.symm hl
  rcases h with i | i <;> by_cases he : e = 1 <;>
    (by_cases h1 : i = j
     on_goal 2 => by_cases h2 : i = k) <;>
    first
    | subst h1; simp only [he, ite_true, ite_false, gen, Sum.elim_inl, Sum.elim_inr]
    | subst h2; simp only [he, hkj, ite_true, ite_false, gen, Sum.elim_inl, Sum.elim_inr]
    | simp only [he, h1, h2, ite_true, ite_false, gen, Sum.elim_inl, Sum.elim_inr]
  · exact h4.pos_a htu
  · exact h4.pos_b htu
  · exact (hoA i h1 h2).1
  · exact h4.neg_a htu
  · exact h4.neg_b htu
  · exact (hoA i h1 h2).2
  · exact h4.pos_c htu
  · exact h4.pos_d htu
  · rw [mul_smul_comm, smul_mul_assoc, (hoC i h1 h2).1]
  · exact h4.neg_c htu
  · exact h4.neg_d htu
  · rw [mul_smul_comm, smul_mul_assoc, (hoC i h1 h2).2]

theorem Fermions.even_letter (H : Fermions α γ ε) (l : J × J × ℤˣ) :
    ε (opL α γ t u l) = opL α γ t u l := by
  unfold opL; split_ifs <;> simp [Spos, Sneg, H.εα, H.εγ, ← neg_add, -neg_add_rev]

/-- The operator of a word normalises the scaled algebra. -/
theorem Fermions.normalises (H : Fermions α γ ε) (htu : t * u = 1) (w : List (J × J × ℤˣ))
    (hw : ∀ l ∈ w, l.1 ≠ l.2.1) :
    Normalises α γ ε (1 + t) (opW α γ t u w) (wordSub t u w) := by
  refine ⟨?_, ?_, fun g => ?_⟩
  · rw [opW, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => H.even_letter l
  · induction w with
    | nil => intro v; simp [opW, wordSub]
    | cons l w ih =>
      intro v
      have h1 : ∀ v, opL α γ t u l * rhoF α γ (1 + t) v = rhoF α γ (1 + t)
          (FreeAlgebra.lift R (letterImg t u l (FreeAlgebra.ι R)) v) * opL α γ t u l := by
        intro v
        rw [rhoF, lift_letter]
        induction v using FreeAlgebra.induction with
        | grade0 r => simp [Algebra.commutes]
        | grade1 g =>
          rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
          exact H.conj_letter htu (hw l List.mem_cons_self) g
        | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
        | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
      have h2 : opW α γ t u (l :: w) = opL α γ t u l * opW α γ t u w := by simp [opW]
      rw [h2, mul_assoc, ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)), ← mul_assoc, h1, wordSub,
        AlgHom.comp_apply, mul_assoc]
  · rw [← ev_epsF, ← epsF_word]
    simp [epsF]

/-! ### Surjectivity -/

theorem sq_zero_of_odd {ι' : Type*} (h2 : IsUnit (2 : R)) {o : Gr R ι'} (ho : hat o = -o) :
    o * o = 0 := by
  have h := odd_anticomm ho ho
  have h3 : (2 : R) • (o * o) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  exact (h2.smul_eq_zero).1 h3

theorem ev_lift (z : J ⊕ J → Gr R (J ⊕ J)) (σ : Gr R (J ⊕ J) →ₐ[R] Gr R (J ⊕ J))
    (hσ : ∀ g, σ (gen1 R g) = z g) (v : Free R J) : FreeAlgebra.lift R z v = σ (ev v) := by
  have : FreeAlgebra.lift R z = σ.comp ev := by
    refine FreeAlgebra.hom_ext (funext fun h => ?_)
    simp [ev, hσ]
  exact DFunLike.congr_fun this v

theorem gg_mem (g : J ⊕ J) : gen1 R g ∈ fil R (J ⊕ J → R) 1 := ι_mem_fil _

theorem three_mem {a b c : Gr R (J ⊕ J)} (ha : a ∈ fil R (J ⊕ J → R) 1)
    (hb : b ∈ fil R (J ⊕ J → R) 1) (hc : c ∈ fil R (J ⊕ J → R) 1) :
    a * (b * c) ∈ fil R (J ⊕ J → R) 2 := by
  have h := fil_mul_mem ha (fil_mul_mem hb hc)
  exact fil_antitone (show 2 ≤ 1 + (1 + 1) by norm_num) h

theorem letterImg_mem (t u : R) (l : J × J × ℤˣ) (h : J ⊕ J) :
    letterImg t u l (gen1 R) h ∈ fil R (J ⊕ J → R) 1 := by
  have h3 : ∀ a b c : J ⊕ J, gen1 R a * (gen1 R b * gen1 R c) ∈ fil R (J ⊕ J → R) 1 := fun a b c =>
    fil_succ_le 1 (three_mem (gg_mem a) (gg_mem b) (gg_mem c))
  unfold letterImg
  rcases h with i | i <;> split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
    repeat with_reducible first
      | apply Submodule.add_mem
      | apply Submodule.sub_mem
      | apply Submodule.neg_mem
      | apply Submodule.smul_mem
      | exact h3 _ _ _
      | exact gg_mem _

/-- The linear combinations of the symbols `C j`. -/
def cSpan (R J : Type*) [CommRing R] : Submodule R (Free R J) :=
  Submodule.span R (Set.range fun j => FreeAlgebra.ι R (Sum.inr j))

theorem letter_onto (htu : t * u = 1) {l : J × J × ℤˣ} (hl : l.1 ≠ l.2.1) {c : Free R J}
    (hc : c ∈ cSpan R J) : ∃ c' ∈ cSpan R J,
      FreeAlgebra.lift R (letterImg t u l (gen1 R)) c' - ev c ∈ fil R (J ⊕ J → R) 2 := by
  induction hc using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha1, ha2⟩ := ha
    obtain ⟨b', hb1, hb2⟩ := hb
    refine ⟨a' + b', Submodule.add_mem _ ha1 hb1, ?_⟩
    rw [map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ ha2 hb2
  | smul r a _ ha =>
    obtain ⟨a', ha1, ha2⟩ := ha
    refine ⟨r • a', Submodule.smul_mem _ _ ha1, ?_⟩
    rw [map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha2
  | mem c hc =>
    obtain ⟨i, rfl⟩ := hc
    obtain ⟨j, k, e⟩ := l
    have hkj : k ≠ j := Ne.symm hl
    have hC : ∀ i, FreeAlgebra.ι R (Sum.inr i) ∈ cSpan R J := fun i => Submodule.subset_span ⟨i, rfl⟩
    have h3 : ∀ a, gen1 R a * (gen1 R (Sum.inr j) * gen1 R (Sum.inr k)) ∈ fil R (J ⊕ J → R) 2 :=
      fun a => three_mem (gg_mem a) (gg_mem _) (gg_mem _)
    have hev : ev (FreeAlgebra.ι R (Sum.inr i)) = gen1 R (Sum.inr i : J ⊕ J) := by simp [ev]
    simp only [hev]
    by_cases he : e = 1
    · have hj : letterImg t u (j, k, e) (gen1 R) (Sum.inr j) = -(u • gen1 R (Sum.inr k)) +
          u • (gen1 R (Sum.inl j) * (gen1 R (Sum.inr j) * gen1 R (Sum.inr k))) := by simp [letterImg, he]
      have hk : letterImg t u (j, k, e) (gen1 R) (Sum.inr k) = -gen1 R (Sum.inr j) +
          (1 - u) • gen1 R (Sum.inr k) +
          (u - 1) • (gen1 R (Sum.inl j) * (gen1 R (Sum.inr j) * gen1 R (Sum.inr k))) -
          gen1 R (Sum.inl k) * (gen1 R (Sum.inr j) * gen1 R (Sum.inr k)) := by simp [letterImg, he, hkj]
      by_cases h1 : i = j
      · subst h1
        refine ⟨-FreeAlgebra.ι R (Sum.inr k) - ((1 - u) * t) • FreeAlgebra.ι R (Sum.inr i),
          Submodule.sub_mem _ (Submodule.neg_mem _ (hC _)) (Submodule.smul_mem _ _ (hC _)), ?_⟩
        rw [map_sub, map_neg, map_smul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, hj, hk]
        have := Submodule.add_mem _ (Submodule.smul_mem _ (-(u - 1) - (1 - u) * t * u) (h3 (Sum.inl i)))
          (h3 (Sum.inl k))
        convert this using 1
        match_scalars <;> close_tu htu
      · by_cases h2 : i = k
        · subst h2
          refine ⟨-(t • FreeAlgebra.ι R (Sum.inr j)),
            Submodule.neg_mem _ (Submodule.smul_mem _ _ (hC _)), ?_⟩
          rw [map_neg, map_smul, FreeAlgebra.lift_ι_apply, hj]
          have := Submodule.smul_mem _ (-(t * u)) (h3 (Sum.inl j))
          convert this using 1
          match_scalars <;> close_tu htu
        · exact ⟨_, hC i, by simp [letterImg, he, h1, h2]⟩
    · have hj : letterImg t u (j, k, e) (gen1 R) (Sum.inr j) = (1 - t) • gen1 R (Sum.inr j) -
          gen1 R (Sum.inr k) + u • (gen1 R (Sum.inl j) * (gen1 R (Sum.inr j) * gen1 R (Sum.inr k))) +
          (u - 1) • (gen1 R (Sum.inl k) * (gen1 R (Sum.inr j) * gen1 R (Sum.inr k))) := by
        simp [letterImg, he]
      have hk : letterImg t u (j, k, e) (gen1 R) (Sum.inr k) = -(t • gen1 R (Sum.inr j)) -
          gen1 R (Sum.inl k) * (gen1 R (Sum.inr j) * gen1 R (Sum.inr k)) := by simp [letterImg, he, hkj]
      by_cases h1 : i = j
      · subst h1
        refine ⟨-(u • FreeAlgebra.ι R (Sum.inr k)),
          Submodule.neg_mem _ (Submodule.smul_mem _ _ (hC _)), ?_⟩
        rw [map_neg, map_smul, FreeAlgebra.lift_ι_apply, hk]
        have := Submodule.smul_mem _ u (h3 (Sum.inl k))
        convert this using 1
        match_scalars <;> close_tu htu
      · by_cases h2 : i = k
        · subst h2
          refine ⟨-FreeAlgebra.ι R (Sum.inr j) - ((1 - t) * u) • FreeAlgebra.ι R (Sum.inr i),
            Submodule.sub_mem _ (Submodule.neg_mem _ (hC _)) (Submodule.smul_mem _ _ (hC _)), ?_⟩
          rw [map_sub, map_neg, map_smul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, hj, hk]
          have := Submodule.add_mem _ (Submodule.smul_mem _ (-u) (h3 (Sum.inl j)))
            (Submodule.smul_mem _ (-(u - 1) + (1 - t) * u) (h3 (Sum.inl i)))
          convert this using 1
          match_scalars <;> close_tu htu
        · exact ⟨_, hC i, by simp [letterImg, he, h1, h2]⟩

theorem word_onto (h2 : IsUnit (2 : R)) (htu : t * u = 1) (w : List (J × J × ℤˣ))
    (hw : ∀ l ∈ w, l.1 ≠ l.2.1) {c : Free R J} (hc : c ∈ cSpan R J) :
    ∃ c' ∈ cSpan R J, ev (wordSub t u w c') - ev c ∈ fil R (J ⊕ J → R) 2 := by
  induction w generalizing c with
  | nil => exact ⟨c, hc, by simp [wordSub]⟩
  | cons l w ih =>
    obtain ⟨c₁, hc₁, h1⟩ := letter_onto htu (hw l List.mem_cons_self) hc
    obtain ⟨c', hc', h3⟩ := ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)) hc₁
    refine ⟨c', hc', ?_⟩
    have ho : ∀ h, hat (letterImg t u l (gen1 R) h) = -letterImg t u l (gen1 R) h :=
      letterImg_odd hat t u l (gen1 R) hat_gg
    let σ : Gr R (J ⊕ J) →ₐ[R] Gr R (J ⊕ J) := grLift (letterImg t u l (gen1 R))
      (fun g h => odd_anticomm (ho g) (ho h)) fun g => sq_zero_of_odd h2 (ho g)
    have hσ : ∀ g, σ (gen1 R g) = letterImg t u l (gen1 R) g := fun g => grLift_gg _ _ _ g
    have h4 : ∀ v, ev (FreeAlgebra.lift R (letterImg t u l (FreeAlgebra.ι R)) v) = σ (ev v) := by
      intro v
      rw [ev, lift_letter]; exact ev_lift _ σ hσ v
    have h5 : ∀ v, σ (ι R v) ∈ fil R (J ⊕ J → R) 1 := by
      intro v
      rw [ι_eq_sum v, map_sum]
      refine Submodule.sum_mem _ fun g _ => ?_
      rw [map_smul, hσ]; exact Submodule.smul_mem _ _ (letterImg_mem t u l g)
    have h6 := map_mem_fil h5 h3
    rw [map_sub, ← h4, ← ev_lift _ σ hσ] at h6
    have h7 := Submodule.add_mem _ h6 h1
    rwa [sub_add_sub_cancel] at h7

/-- The endomorphism `ψ` of a word is onto. -/
theorem psi_surjective (h2 : IsUnit (2 : R)) (htu : t * u = 1) (w : List (J × J × ℤˣ))
    (hw : ∀ l ∈ w, l.1 ≠ l.2.1)
    (hodd : ∀ g : J ⊕ J, hat (ev (wordSub t u w (FreeAlgebra.ι R g))) =
      -ev (wordSub t u w (FreeAlgebra.ι R g))) :
    Function.Surjective (psi hodd fun j => sq_zero_of_odd h2 (hodd (Sum.inr j))) := by
  set ψ := psi hodd fun j => sq_zero_of_odd h2 (hodd (Sum.inr j))
  have h1 : ∀ c ∈ cSpan R J, ψ (ev c) = ev (wordSub t u w c) := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc => obtain ⟨j, rfl⟩ := hc; simp [ψ, psi, ev]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul r a _ ha => simp only [map_smul, ha]
  have h3 : ∀ g : J ⊕ J, ∃ b, ψ b - gen1 R g ∈ fil R (J ⊕ J → R) 2 := by
    rintro (j | j)
    · exact ⟨gen1 R (Sum.inl j), by simp [ψ, psi]⟩
    · obtain ⟨c', hc', h⟩ := word_onto h2 htu w hw (c := FreeAlgebra.ι R (Sum.inr j))
        (Submodule.subset_span ⟨j, rfl⟩)
      refine ⟨ev c', ?_⟩
      rw [h1 _ hc']; simpa [ev] using h
  choose b hb using h3
  refine surjective_of_fil ψ fun v => ⟨∑ g, v g • b g, ?_⟩
  rw [ι_eq_sum v, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (hb g)

end JonesFitting
