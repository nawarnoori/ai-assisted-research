import JonesFitting.Linear
import JonesFitting.Count

/-!
# From a point to the count

`τ` is a functional on a Grassmann algebra over `R` with a rule of integration by parts whose
correction terms vanish at a point `z` modulo `x`. If the point is a family with `r` parameters, that is,
its values generate a Grassmann algebra with `r` generators, then the count applies.
-/

open ExteriorAlgebra Module

namespace JonesFitting

variable {K R G : Type*} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Fintype G]
  [DecidableEq G] {r : ℕ}

/-- The element of the Grassmann algebra over `R` that belongs to a vector over `K`; only the active
generators `g` with `P g` are used. -/
noncomputable def emb (c : K →+* R) (P : G → Prop) [DecidablePred P] (v : {g // P g} → K) : Gr R G :=
  ∑ g, c (v g) • gen1 R g.1

theorem hat_emb (c : K →+* R) (P : G → Prop) [DecidablePred P] (v : {g // P g} → K) :
    hat (emb c P v) = -emb c P v := by simp [emb, map_sum]

/-- The derivative dual to a functional on the vectors. -/
noncomputable def dcomb (c : K →+* R) (P : G → Prop) [DecidablePred P] (d : ({g // P g} → K) →ₗ[K] K) :
    Gr R G →ₗ[R] Gr R G := ∑ g : {g // P g}, c (d (Pi.single g 1)) • dd g.1

section dcomb

variable (c : K →+* R) (P : G → Prop) [DecidablePred P] (d : ({g // P g} → K) →ₗ[K] K)

theorem dcomb_mul (a b : Gr R G) :
    dcomb c P d (a * b) = dcomb c P d a * b + hat a * dcomb c P d b := by
  simp only [dcomb, LinearMap.sum_apply, LinearMap.smul_apply, dd_mul, smul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

theorem dcomb_algebraMap (a : R) : dcomb c P d (algebraMap R (Gr R G) a) = 0 := by
  simp [dcomb, dd_algebraMap]

theorem hat_dcomb (a : Gr R G) : hat (dcomb c P d a) = -dcomb c P d (hat a) := by
  simp only [dcomb, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hat_dd, smul_neg,
    Finset.sum_neg_distrib]

theorem dcomb_emb (v : {g // P g} → K) :
    dcomb c P d (emb c P v) = algebraMap R _ (c (d v)) := by
  have h1 : ∀ (g h : {g // P g}), dd g.1 (gen1 R h.1) = if g = h then (1 : Gr R G) else 0 := by
    intro g h
    have := dd_gg_mul (R := R) g.1 h.1 1
    rw [mul_one] at this
    rw [this, show dd g.1 (1 : Gr R G) = 0 from by
      have := dd_algebraMap (R := R) g.1 1; rwa [map_one] at this, mul_zero, sub_zero]
    simp only [Subtype.ext_iff]
  have h2 : d v = ∑ g, v g * d (Pi.single g 1) := by
    conv_lhs => rw [← (Pi.basisFun K {g // P g}).sum_repr v]
    simp [map_sum]
  simp only [dcomb, emb, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h1, h2,
    map_mul, Algebra.algebraMap_eq_smul_one]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h3 : ∀ x : {g // P g}, c (d (Pi.single x 1)) • (if x = g then (1 : Gr R G) else 0) =
      if x = g then c (d (Pi.single g 1)) • (1 : Gr R G) else 0 := by
    intro x; by_cases h : x = g
    · subst h; simp
    · simp [h]
  simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_mul_smul_comm, mul_one,
    smul_smul]

end dcomb

/-- The algebra map `Gr K (Fin r) → Gr R G` with given odd values of the generators. -/
theorem exists_grLift (c : K →+* R) (U : Fin r → Gr R G) (hU : ∀ i, hat (U i) = -U i)
    (hU0 : ∀ i, U i * U i = 0) : ∃ F : Gr K (Fin r) →+* Gr R G, (∀ i, F (gen1 K i) = U i) ∧
      ∀ k, F (algebraMap K _ k) = algebraMap R _ (c k) := by
  letI : Algebra K (Gr R G) := ((algebraMap R (Gr R G)).comp c).toAlgebra' fun k b =>
    Algebra.commutes (c k) b
  let F : Gr K (Fin r) →ₐ[K] Gr R G :=
    grLift U (fun i j => odd_anticomm (hU i) (hU j)) hU0
  exact ⟨F.toRingHom, fun i => grLift_gg _ _ _ i, fun k => F.commutes k⟩

/-- If every active generator kills `T`, then `T` is divisible by the product of any list of distinct
active generators. -/
theorem exists_eq_lp_mul {T : Gr R G} : ∀ L : List G, L.Nodup → (∀ g ∈ L, gen1 R g * T = 0) →
    ∃ T', T = lp (gen1 R) L * T' := by
  intro L
  induction L with
  | nil => exact fun _ _ => ⟨T, by simp⟩
  | cons g L ih =>
    intro hL hT
    rw [List.nodup_cons] at hL
    obtain ⟨T', hT'⟩ := ih hL.2 fun h hh => hT h (List.mem_cons_of_mem _ hh)
    have h1 : T = gen1 R g * dd g T := by
      have := dd_gg_mul (R := R) g g T
      rw [hT g List.mem_cons_self, map_zero, if_pos rfl] at this
      exact (sub_eq_zero.1 this.symm)
    refine ⟨(-1 : R) ^ L.length • dd g T', ?_⟩
    have h2 := der_lp (R := R) (θ := gen1 R) (D := dd g) (a := g) (fun b hb h => by
      rw [dd_gg_mul, if_neg (Ne.symm hb), zero_sub]) hL.1 T'
    rw [← hT'] at h2
    rw [lp_cons, mul_smul_comm, mul_assoc, ← mul_smul_comm, ← h2]
    exact h1

/-- **The count at a point.** -/
theorem point_count (c : K →+* R) (res : R →+* K) {x : R} (hx : x ≠ 0)
    (hxr : ∀ a, ∃ a', a = c (res a) + x * a') {P : G → Prop} [DecidablePred P]
    {z : G → Gr K (Fin r)} (hodd : ∀ g, hat (z g) = -z g) (hz0 : ∀ g, ¬ P g → z g = 0)
    (hz : Algebra.adjoin K (Set.range z) = ⊤) (zb : Gr R G →+* Gr K (Fin r))
    (hzb : ∀ g, zb (gen1 R g) = z g) (hzb' : ∀ a, zb (algebraMap R _ a) = algebraMap K _ (res a))
    {τ : Gr R G →ₗ[R] R} (hτ : ∀ g, ¬ P g → ∀ f, τ (gen1 R g * f) = 0)
    (hparts : ∀ g, P g → ∃ f₀ m, zb f₀ = 0 ∧
      ∀ h, x * τ (dd g h) = τ (hat h * f₀) + x * τ (hat h * m))
    {N : ℕ} (hN : Fintype.card {g // P g} = 2 * N) {L₀ : List G} (hL₀ : L₀.Nodup)
    (hL₀' : ∀ g ∈ L₀, P g) (htop : ∀ f, x ^ N ∣ τ (lp (gen1 R) L₀ * f)) :
    x ^ (r / 2) ∣ τ 1 := by
  classical
  let z' : {g // P g} → Gr K (Fin r) := fun g => z g.1
  have hz' : Algebra.adjoin K (Set.range z') = ⊤ := by
    rw [eq_top_iff, ← hz]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, rfl⟩
    by_cases hg : P g
    · exact Algebra.subset_adjoin ⟨⟨g, hg⟩, rfl⟩
    · change z g ∈ _; rw [hz0 g hg]; exact Subalgebra.zero_mem _
  obtain ⟨p, hp, bb, φ, hφ, hφb⟩ := exists_normal_form (z := z') (fun g => hodd _) hz'
  let U : Fin r → Gr R G := fun i => emb c P (bb (Sum.inr i))
  have sq0 : ∀ o : Gr R G, hat o = -o → o * o = 0 := by
    intro o ho
    have h := odd_anticomm ho ho
    have h2 : (2 : R) • (o * o) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    have h3 : c (1 / 2) * 2 = 1 := by
      rw [← map_ofNat c 2, ← map_mul]; norm_num
    calc o * o = (c (1 / 2) * 2) • (o * o) := by rw [h3, one_smul]
      _ = 0 := by rw [mul_smul, h2, smul_zero]
  have hU : ∀ i, hat (U i) = -U i := fun i => hat_emb _ _ _
  obtain ⟨F, hF, hF'⟩ := exists_grLift c U hU fun i => sq0 _ (hU i)
  have hFsmul : ∀ (k : K) b, F (k • b) = c k • F b := fun k b => by
    rw [Algebra.smul_def, map_mul, hF', ← Algebra.smul_def]
  have hFhat : ∀ b, F (hat b) = hat (F b) := by
    intro b
    induction b using gr_induction with
    | h1 k => rw [AlgHom.commutes, hF', AlgHom.commutes]
    | h2 a b ha hb => simp only [map_add, ha, hb]
    | h3 k a ha => rw [map_smul, hFsmul, hFsmul, map_smul, ha]
    | h4 i a ha => simp only [map_mul, hat_gg, map_neg, hF, hU, ha]
  -- the function `v ↦ F (φ (z v))` and the elements `y v`
  let f : ({g // P g} → K) → Gr R G := fun v => F (φ (lval z' v))
  have hfodd : ∀ v, hat (f v) = -f v := fun v => by
    change hat (F _) = -F _
    rw [← hFhat, ← hφ, hat_lval (fun g => hodd _), map_neg, map_neg]
  let y : ({g // P g} → K) → Gr R G := fun v => emb c P v - f v
  have hyodd : ∀ v, hat (y v) = -y v := fun v => by
    change hat (emb c P v - f v) = -(emb c P v - f v)
    rw [map_sub, hat_emb, hfodd]; abel
  have hyU : ∀ i, y (bb (Sum.inr i)) = 0 := fun i => by
    change U i - F (φ (lval z' (bb (Sum.inr i)))) = 0
    rw [hφb, hF, sub_self]
  have hylin : ∀ v, y v = ∑ q, c (bb.repr v (Sum.inl q)) • y (bb (Sum.inl q)) := by
    have hadd : ∀ v w, y (v + w) = y v + y w := fun v w => by
      simp only [y, f, emb, map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
    have hsm : ∀ (k : K) v, y (k • v) = c k • y v := fun k v => by
      simp only [y, f, emb, map_smul, hFsmul, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul,
        smul_sub, Finset.smul_sum]
    have hz : y 0 = 0 := by simpa using hsm 0 0
    have hsum : ∀ (s : Finset (Fin p ⊕ Fin r)) (w : Fin p ⊕ Fin r → ({g // P g} → K)),
        y (∑ a ∈ s, w a) = ∑ a ∈ s, y (w a) := by
      intro s w
      induction s using Finset.induction_on with
      | empty => simpa using hz
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    intro v
    conv_lhs => rw [← bb.sum_repr v, hsum, Fintype.sum_sum_type]
    simp only [hsm, hyU, smul_zero, Finset.sum_const_zero, add_zero]
  -- elements that vanish at the point modulo `x`
  let I : Gr R G → Prop := fun b => ∃ (b₁ : Fin p → Gr R G) (b' : Gr R G) (b₂ : G → Gr R G),
    b = ∑ q, y (bb (Sum.inl q)) * b₁ q + x • b' + ∑ g, if P g then 0 else gen1 R g * b₂ g
  have hI0 : I 0 := ⟨0, 0, 0, by simp⟩
  have hIadd : ∀ a b, I a → I b → I (a + b) := by
    rintro _ _ ⟨a₁, a', a₂, rfl⟩ ⟨b₁, b', b₂, rfl⟩
    refine ⟨a₁ + b₁, a' + b', a₂ + b₂, ?_⟩
    have h1 : ∀ g, (if P g then (0 : Gr R G) else gen1 R g * (a₂ + b₂) g) =
        (if P g then 0 else gen1 R g * a₂ g) + if P g then 0 else gen1 R g * b₂ g := fun g => by
      split_ifs <;> simp [mul_add]
    rw [Finset.sum_congr rfl fun g _ => h1 g]
    simp only [Finset.sum_add_distrib, Pi.add_apply, mul_add, smul_add]; abel
  have hImul : ∀ a b, I a → I (a * b) := by
    rintro _ b ⟨a₁, a', a₂, rfl⟩
    refine ⟨fun q => a₁ q * b, a' * b, fun g => a₂ g * b, ?_⟩
    simp only [add_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, ite_mul, zero_mul]
  have hIodd : ∀ o a, hat o = -o → I a → I (o * a) := by
    rintro o _ ho ⟨a₁, a', a₂, rfl⟩
    refine ⟨fun q => -(o * a₁ q), o * a', fun g => -(o * a₂ g), ?_⟩
    simp only [mul_add, Finset.mul_sum, mul_smul_comm, mul_ite, mul_zero, mul_neg]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, odd_anticomm ho (hyodd _), neg_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [← mul_assoc, odd_anticomm ho (hat_gg _), neg_mul, mul_assoc]
  have hIsmul : ∀ (a : R) b, I b → I (a • b) := by
    intro a b hb
    rw [Algebra.smul_def, Algebra.commutes]; exact hImul _ _ hb
  have hIx : ∀ b, I (x • b) := fun b => ⟨0, b, 0, by simp⟩
  have hIy : ∀ v, I (y v) := by
    intro v
    rw [hylin]
    refine Finset.sum_induction _ I hIadd hI0 fun q _ => hIsmul _ _ ?_
    exact ⟨Pi.single q 1, 0, 0, by simp [Pi.single_apply]⟩
  have hker : ∀ b, I (b - F (φ (zb b))) := by
    intro b
    induction b using gr_induction with
    | h1 a =>
      obtain ⟨a', ha'⟩ := hxr a
      have h1 : (algebraMap R (Gr R G) a) - F (φ (zb (algebraMap R _ a))) =
          x • algebraMap R _ a' := by
        rw [hzb', AlgHom.commutes, hF', ← map_sub, Algebra.smul_def, ← map_mul]
        congr 1; linear_combination ha'
      rw [h1]; exact hIx _
    | h2 a b ha hb =>
      have := hIadd _ _ ha hb
      simp only [map_add]; convert this using 1; abel
    | h3 a b hb =>
      obtain ⟨a', ha'⟩ := hxr a
      have h1 : a • b - F (φ (zb (a • b))) = a • (b - F (φ (zb b))) + x • (a' • F (φ (zb b))) := by
        rw [Algebra.smul_def a b, map_mul, hzb', ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
          hFsmul, smul_sub, smul_smul]
        have h2 : a • F (φ (zb b)) = (c (res a) + x * a') • F (φ (zb b)) := by rw [← ha']
        rw [h2, add_smul]; abel
      rw [h1]; exact hIadd _ _ (hIsmul _ _ hb) (hIx _)
    | h4 g b hb =>
      by_cases hg : P g
      · have h1 : gen1 R g = emb c P (Pi.single ⟨g, hg⟩ 1) := by
          simp [emb, Pi.single_apply, apply_ite c]
        have h2 : f (Pi.single ⟨g, hg⟩ 1) = F (φ (z g)) := by
          have : lval z' (Pi.single ⟨g, hg⟩ 1) = z g := by simp [lval_apply, Pi.single_apply, z']
          simp only [f, this]
        have h3 : gen1 R g * b - F (φ (zb (gen1 R g * b))) =
            y (Pi.single ⟨g, hg⟩ 1) * b + f (Pi.single ⟨g, hg⟩ 1) * (b - F (φ (zb b))) := by
          rw [map_mul, hzb, map_mul, map_mul, ← h2]
          change _ = (emb c P _ - f _) * b + _
          rw [← h1]; noncomm_ring
        rw [h3]
        exact hIadd _ _ (hImul _ _ (hIy _)) (hIodd _ _ (hfodd _) hb)
      · rw [map_mul, hzb, hz0 g hg, zero_mul, map_zero, map_zero, sub_zero]
        refine ⟨0, 0, Pi.single g b, ?_⟩
        have h1 : ∀ h, (if P h then (0 : Gr R G) else gen1 R h * (Pi.single g b : G → Gr R G) h) =
            if h = g then gen1 R g * b else 0 := by
          intro h
          by_cases hh : h = g
          · subst hh; simp [hg]
          · simp [hh]
        simp [h1]
  -- the rule of integration by parts in terms of the elements `y`
  let Form : Gr R G → R → Prop := fun h v => ∃ (b : Fin p → Gr R G) (b' : Gr R G),
    v = ∑ q, τ (y (bb (Sum.inl q)) * h * b q) + x * τ (hat h * b')
  have hform_add : ∀ h v w, Form h v → Form h w → Form h (v + w) := by
    rintro h _ _ ⟨a, a', rfl⟩ ⟨b, b', rfl⟩
    refine ⟨a + b, a' + b', ?_⟩
    simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]; ring
  have hform_smul : ∀ h (k : R) v, Form h v → Form h (k * v) := by
    rintro h k _ ⟨a, a', rfl⟩
    refine ⟨fun q => k • a q, k • a', ?_⟩
    simp only [mul_smul_comm, map_smul, smul_eq_mul, mul_add, Finset.mul_sum]; ring
  have hform_zero : ∀ h, Form h 0 := fun h => ⟨0, 0, by simp⟩
  have hform_dd : ∀ g, P g → ∀ h, Form h (x * τ (dd g h)) := by
    intro g hg h
    obtain ⟨f₀, m, hf₀, hm⟩ := hparts g hg
    have h1 := hker f₀
    rw [hf₀, map_zero, map_zero, sub_zero] at h1
    obtain ⟨b₁, b', b₂, hb⟩ := h1
    refine ⟨b₁, b' + m, ?_⟩
    rw [hm h]
    nth_rewrite 1 [hb]
    have h2 : ∀ g, τ (hat h * (if P g then (0 : Gr R G) else gen1 R g * b₂ g)) = 0 := by
      intro g
      split_ifs with hg
      · simp
      · rw [← mul_assoc, ← odd_mul (hat_gg g), mul_assoc, hτ g hg]
    have h3 : ∀ q, hat h * (y (bb (Sum.inl q)) * b₁ q) = y (bb (Sum.inl q)) * h * b₁ q := by
      intro q; rw [← mul_assoc, ← odd_mul (hyodd _)]
    simp only [mul_add, Finset.mul_sum, map_add, map_sum, h2, h3, mul_smul_comm, map_smul,
      smul_eq_mul, Finset.sum_const_zero]
    ring
  have hform_dcomb : ∀ d h, Form h (x * τ (dcomb c P d h)) := by
    intro d h
    have h1 : x * τ (dcomb c P d h) =
        ∑ g : {g // P g}, c (d (Pi.single g 1)) * (x * τ (dd g.1 h)) := by
      simp only [dcomb, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    exact Finset.sum_induction _ (Form h) (hform_add h) (hform_zero h)
      fun g _ => hform_smul _ _ _ (hform_dd g.1 g.2 h)
  -- the derivatives of the elements `F b`
  let dl : Fin p ⊕ Fin r → (Gr R G →ₗ[R] Gr R G) := fun a => dcomb c P (bb.coord a)
  have hdemb : ∀ a b, dl a (emb c P (bb b)) = if a = b then 1 else 0 := by
    intro a b
    change dcomb c P (bb.coord a) _ = _
    rw [dcomb_emb]; simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hdF : ∀ q b, dl (Sum.inl q) (F b) = 0 := by
    intro q b
    induction b using gr_induction with
    | h1 k => rw [hF']; exact dcomb_algebraMap _ _ _ _
    | h2 a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | h3 k a ha => rw [hFsmul, map_smul, ha, smul_zero]
    | h4 i a ha =>
      rw [map_mul, hF]
      refine (dcomb_mul _ _ _ _ _).trans ?_
      have h1 : dcomb c P (bb.coord (Sum.inl q)) (U i) = 0 := by
        have := hdemb (Sum.inl q) (Sum.inr i); simpa using this
      change dcomb c P (bb.coord (Sum.inl q)) (F a) = 0 at ha
      rw [h1, ha, zero_mul, mul_zero, add_zero]
  let cc : Fin r → Fin p → Gr R G := fun i q => dl (Sum.inr i) (f (bb (Sum.inl q)))
  have hcc : ∀ i q, hat (cc i q) = cc i q := by
    intro i q
    change hat (dcomb c P _ (f _)) = dcomb c P _ (f _)
    rw [hat_dcomb, hfodd, map_neg, neg_neg]
  let D : Fin p ⊕ Fin r → (Gr R G →ₗ[R] Gr R G) := Sum.elim (fun q => dl (Sum.inl q))
    fun i => dl (Sum.inr i) + ∑ q, dl (Sum.inl q) ∘ₗ LinearMap.mulLeft R (cc i q)
  let θ : Fin p ⊕ Fin r → Gr R G := Sum.elim (fun q => y (bb (Sum.inl q))) U
  have hθ : ∀ a, hat (θ a) = -θ a := by
    rintro (q | i)
    · exact hyodd _
    · exact hU i
  have hmul : ∀ a o h, hat o = -o → dl a (o * h) = dl a o * h - o * dl a h := by
    intro a o h ho
    refine (dcomb_mul c P _ o h).trans ?_
    rw [ho, neg_mul, sub_eq_add_neg]
  have hdy : ∀ q q', dl (Sum.inl q) (y (bb (Sum.inl q'))) = if q = q' then 1 else 0 := by
    intro q q'
    change dl _ (emb c P _ - F _) = _
    rw [map_sub, hdemb, hdF, sub_zero]; simp
  have hdU : ∀ a i, dl a (U i) = if a = Sum.inr i then 1 else 0 := fun a i => hdemb _ _
  have hdy' : ∀ i q, dl (Sum.inr i) (y (bb (Sum.inl q))) = -cc i q := by
    intro i q
    change dl _ (emb c P _ - f _) = _
    rw [map_sub, hdemb]; simp [cc]
  have H : CountData x N τ hat θ D := by
    refine ⟨fun a b => odd_anticomm (hθ a) (hθ b), fun q => sq0 _ (hθ _), hθ, ?_, ?_, ?_, ?_⟩
    · rintro (q | i) h
      · change dl (Sum.inl q) (y (bb (Sum.inl q)) * h) = h - y (bb (Sum.inl q)) * dl (Sum.inl q) h
        rw [hmul _ _ _ (hyodd _), hdy]; simp
      · simp only [D, θ, Sum.elim_inr, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.comp_apply, LinearMap.mulLeft_apply]
        have h1 : ∀ q, dl (Sum.inl q) (cc i q * (U i * h)) =
            -(U i * dl (Sum.inl q) (cc i q * h)) := by
          intro q
          rw [← mul_assoc, even_mul (hcc i q), mul_assoc, hmul _ _ _ (hU i), hdU]; simp
        rw [hmul _ _ _ (hU i), hdU, Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_neg_distrib,
          mul_add, Finset.mul_sum]
        simp; abel
    · rintro (q | i) (q' | i') hne h
      · change dl (Sum.inl q) (y (bb (Sum.inl q')) * h) = -(y (bb (Sum.inl q')) * dl (Sum.inl q) h)
        have : q ≠ q' := fun h => hne (by rw [h])
        rw [hmul _ _ _ (hyodd _), hdy]; simp [this]
      · change dl (Sum.inl q) (U i' * h) = -(U i' * dl (Sum.inl q) h)
        rw [hmul _ _ _ (hU i'), hdU]; simp
      · simp only [D, θ, Sum.elim_inr, Sum.elim_inl, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.comp_apply, LinearMap.mulLeft_apply]
        have h1 : ∀ q, dl (Sum.inl q) (cc i q * (y (bb (Sum.inl q')) * h)) =
            (if q = q' then cc i q * h else 0) -
              y (bb (Sum.inl q')) * dl (Sum.inl q) (cc i q * h) := by
          intro q
          rw [← mul_assoc, even_mul (hcc i q), mul_assoc, hmul _ _ _ (hyodd _), hdy]
          split_ifs <;> simp
        rw [hmul _ _ _ (hyodd _), hdy', Finset.sum_congr rfl fun q _ => h1 q,
          Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
        simp; abel
      · simp only [D, θ, Sum.elim_inr, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.comp_apply, LinearMap.mulLeft_apply]
        have hii : i ≠ i' := fun h => hne (by rw [h])
        have h1 : ∀ q, dl (Sum.inl q) (cc i q * (U i' * h)) =
            -(U i' * dl (Sum.inl q) (cc i q * h)) := by
          intro q
          rw [← mul_assoc, even_mul (hcc i q), mul_assoc, hmul _ _ _ (hU i'), hdU]; simp
        rw [hmul _ _ _ (hU i'), hdU, Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_neg_distrib,
          mul_add, Finset.mul_sum]
        simp [hii]; abel
    · rintro (q | i) h
      · exact hform_dcomb _ h
      · have h1 : x * τ (D (Sum.inr i) h) = x * τ (dl (Sum.inr i) h) +
            ∑ q, x * τ (dl (Sum.inl q) (cc i q * h)) := by
          simp only [D, Sum.elim_inr, LinearMap.add_apply, LinearMap.sum_apply,
            LinearMap.comp_apply, LinearMap.mulLeft_apply, map_add, map_sum, mul_add,
            Finset.mul_sum]
        have h2 : ∀ q, Form h (x * τ (dl (Sum.inl q) (cc i q * h))) := by
          intro q
          obtain ⟨b, b', hb⟩ := hform_dcomb (bb.coord (Sum.inl q)) (cc i q * h)
          refine ⟨fun q' => cc i q * b q', cc i q * b', hb.trans ?_⟩
          have h3 : ∀ q', y (bb (Sum.inl q')) * (cc i q * h) * b q' =
              y (bb (Sum.inl q')) * h * (cc i q * b q') := by
            intro q'
            rw [even_mul (hcc i q) h]; simp only [mul_assoc]
          have h4 : hat (cc i q * h) * b' = hat h * (cc i q * b') := by
            rw [map_mul, hcc, even_mul (hcc i q), mul_assoc]
          simp only [h3, h4]
        rw [h1]
        exact hform_add h _ _ (hform_dcomb _ h)
          (Finset.sum_induction _ (Form h) (hform_add h) (hform_zero h) fun q _ => h2 q)
    · intro L _ hall f₁
      have h1 : ∀ a, θ a * lp θ L = 0 := fun a =>
        mul_lp_eq_zero (fun a b => odd_anticomm (hθ a) (hθ b)) (sq0 _ (hθ a)) (hall a)
      have h2 : ∀ b, F b * lp θ L = algebraMap R _ (c (cst b)) * lp θ L := by
        intro b
        induction b using gr_induction with
        | h1 k => rw [hF', AlgHom.commutes]; rfl
        | h2 a b ha hb => simp only [map_add, add_mul, ha, hb]
        | h3 k a ha =>
          rw [hFsmul, smul_mul_assoc, ha, map_smul, smul_eq_mul, map_mul c, map_mul (algebraMap R _),
            mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def]
        | h4 i a ha =>
          have h3 : cst (gen1 K i) = 0 := cst_ι _
          have h4 : U i * lp θ L = 0 := h1 (Sum.inr i)
          rw [map_mul F, map_mul cst, h3, zero_mul, map_zero, map_zero, zero_mul, mul_assoc, ha,
            ← mul_assoc, ← Algebra.commutes, mul_assoc, hF, h4, mul_zero]
      have h3 : ∀ g ∈ L₀, gen1 R g * lp θ L = 0 := by
        intro g hg
        have h4 : gen1 R g = y (Pi.single ⟨g, hL₀' g hg⟩ 1) + f (Pi.single ⟨g, hL₀' g hg⟩ 1) := by
          have : gen1 R g = emb c P (Pi.single ⟨g, hL₀' g hg⟩ 1) := by
            simp [emb, Pi.single_apply, apply_ite c]
          rw [this]; simp only [y]; abel
        have h5 : cst (φ (lval z' (Pi.single ⟨g, hL₀' g hg⟩ 1))) = 0 := by
          refine cst_of_odd ?_
          rw [← hφ, hat_lval (fun g => hodd _), map_neg]
        rw [h4, add_mul, hylin, Finset.sum_mul]
        have h6 : ∀ q, (c (bb.repr (Pi.single ⟨g, hL₀' g hg⟩ 1) (Sum.inl q)) • y (bb (Sum.inl q))) *
            lp θ L = 0 := fun q => by
          rw [smul_mul_assoc]; exact (congrArg _ (h1 (Sum.inl q))).trans (smul_zero _)
        rw [Finset.sum_eq_zero fun q _ => h6 q, zero_add]
        change F _ * _ = 0
        rw [h2, h5, map_zero, map_zero, zero_mul]
      obtain ⟨T', hT'⟩ := exists_eq_lp_mul L₀ hL₀ h3
      rw [hT', mul_assoc]; exact htop _
  have h1 := H.dvd_one hx
  have hle : (p + 1) / 2 ≤ N := by omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
  rw [he, pow_add] at h1
  have h2 : x ^ e ∣ τ 1 := (mul_dvd_mul_iff_left (pow_ne_zero _ hx)).1 h1
  rwa [show r / 2 = e by omega]

end JonesFitting
