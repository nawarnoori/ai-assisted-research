import Weighted.Curves

/-!
# A second count of the closed curves

Give each gap of the picture one of four colours. In a shaded gap the turn-back lets the colour change
freely, in an unshaded gap it forces the two neighbouring gaps to have the same colour. This gives a
representation of the Temperley-Lieb algebra with loop value `2`, and its trace is, up to a power of `2`,
a Markov trace. So its values on pictures are again powers of `2` with the number of closed curves.
-/

open Matrix Finset Function TauCeti TauCeti.TemperleyLieb

namespace Weighted

variable {N : ℕ}

/-- The colour in the gap `g` may change freely; factor `1 / 2`. -/
def opS (g : Fin N) : Matrix (Fin N → Fin 4) (Fin N → Fin 4) ℚ :=
  Matrix.of fun s u => if ∀ l, l ≠ g → s l = u l then 1 / 2 else 0

/-- The colours in the gaps `a` and `d` must agree; factor `2`. -/
def opD (a d : Fin N) : Matrix (Fin N → Fin 4) (Fin N → Fin 4) ℚ :=
  Matrix.of fun s u => if s = u ∧ s a = s d then 2 else 0

theorem opS_mul_apply (g : Fin N) (Y : Matrix (Fin N → Fin 4) (Fin N → Fin 4) ℚ) (s u : Fin N → Fin 4) :
    (opS g * Y) s u = 1 / 2 * ∑ a, Y (update s g a) u := by
  rw [Matrix.mul_apply]
  simp only [opS, of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij' (fun v => v g) (fun a => update s g a) (by simp) ?_ ?_ (by simp) ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro l hl; rw [update_of_ne hl]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    funext l
    by_cases hl : l = g
    · subst hl; simp
    · rw [update_of_ne hl, hv l hl]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    congr 2
    funext l
    by_cases hl : l = g
    · subst hl; simp
    · rw [update_of_ne hl, hv l hl]

theorem opD_mul_apply (a d : Fin N) (Y : Matrix (Fin N → Fin 4) (Fin N → Fin 4) ℚ)
    (s u : Fin N → Fin 4) : (opD a d * Y) s u = if s a = s d then 2 * Y s u else 0 := by
  rw [Matrix.mul_apply]
  simp only [opD, of_apply, ite_mul, zero_mul, ite_and]
  simp

theorem opD_comm (a d : Fin N) : opD a d = opD d a := by
  ext s u; simp only [opD, of_apply, eq_comm]

theorem opS_apply_update (g : Fin N) (s u : Fin N → Fin 4) (a : Fin 4) :
    opS g (update s g a) u = opS g s u := by
  simp only [opS, of_apply]
  congr 1
  refine propext (forall_congr' fun l => ?_)
  by_cases hl : l = g <;> simp [hl]

theorem opS_mul_self (g : Fin N) : opS g * opS g = (2 : ℚ) • opS g := by
  ext s u
  rw [opS_mul_apply, Matrix.smul_apply]
  simp only [opS_apply_update, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp; ring

theorem opD_mul_self (a d : Fin N) : opD a d * opD a d = (2 : ℚ) • opD a d := by
  ext s u
  rw [opD_mul_apply, Matrix.smul_apply]
  simp only [opD, of_apply]
  by_cases h : s a = s d <;> simp [h]

theorem opSDS {g d : Fin N} (h : d ≠ g) : opS g * opD g d * opS g = opS g := by
  ext s u
  rw [mul_assoc, opS_mul_apply]
  simp only [opD_mul_apply, opS_apply_update, update_self, update_of_ne h]
  simp

theorem opDSD {a d : Fin N} (h : a ≠ d) : opD a d * opS d * opD a d = opD a d := by
  ext s u
  rw [mul_assoc, opD_mul_apply]
  by_cases had : s a = s d
  · rw [ite_eq_left had, opS_mul_apply, Finset.sum_eq_single (s d)]
    · rw [update_eq_self]; ring
    · intro b _ hb
      simp only [opD, of_apply, update_self, update_of_ne h]
      rw [ite_eq_right]
      rintro ⟨_, h2⟩
      exact hb (h2.symm.trans had)
    · simp
  · rw [ite_eq_right had]; simp [opD, had]

theorem opS_mul_opS {g g' : Fin N} (h : g ≠ g') (s u : Fin N → Fin 4) :
    (opS g * opS g') s u = if ∀ l, l ≠ g → l ≠ g' → s l = u l then 1 / 4 else 0 := by
  rw [opS_mul_apply, Finset.sum_eq_single (u g)]
  · have : (∀ l, l ≠ g' → update s g (u g) l = u l) ↔ ∀ l, l ≠ g → l ≠ g' → s l = u l := by
      refine forall_congr' fun l => ?_
      by_cases hl : l = g
      · subst hl; simp
      · simp [hl]
    simp only [opS, of_apply, this]
    split_ifs <;> norm_num
  · intro a _ ha
    simp only [opS, of_apply]
    rw [ite_eq_right]
    intro H
    have := H g h
    rw [update_self] at this
    exact ha this
  · simp

theorem opS_comm {g g' : Fin N} (h : g ≠ g') : opS g * opS g' = opS g' * opS g := by
  ext s u
  rw [opS_mul_opS h, opS_mul_opS h.symm]
  congr 1
  exact propext (forall_congr' fun l => ⟨fun H a b => H b a, fun H a b => H b a⟩)

theorem opD_mul_comm (a d a' d' : Fin N) : opD a d * opD a' d' = opD a' d' * opD a d := by
  ext s u
  rw [opD_mul_apply, opD_mul_apply]
  simp only [opD, of_apply]
  by_cases h : s a = s d <;> by_cases h' : s a' = s d' <;> simp [h, h']

theorem opS_opD_comm {g a d : Fin N} (ha : a ≠ g) (hd : d ≠ g) :
    opS g * opD a d = opD a d * opS g := by
  ext s u
  rw [opS_mul_apply, opD_mul_apply]
  simp only [opD, of_apply, update_of_ne ha, update_of_ne hd]
  by_cases h : s a = s d
  · simp only [h, and_true, ite_true, opS, of_apply]
    by_cases h' : ∀ l, l ≠ g → s l = u l
    · rw [ite_eq_left h', Finset.sum_eq_single (u g)]
      · have : update s g (u g) = u := by
          funext l
          by_cases hl : l = g
          · subst hl; simp
          · rw [update_of_ne hl, h' l hl]
        simp [this]
      · intro b _ hb
        rw [ite_eq_right]
        rintro rfl
        simp at hb
      · simp
    · rw [ite_eq_right h', Finset.sum_eq_zero]
      · simp
      · intro b _
        rw [ite_eq_right]
        rintro rfl
        exact h' fun l hl => by simp [hl]
  · simp [h]

/-- The operator of the generator `i`, which lies in the gap `i + 1`. The gaps of parity `c` are
shaded. -/
def pot (c : Bool) (n : ℕ) (i : Fin (n - 1)) :
    Matrix (Fin (n + 1) → Fin 4) (Fin (n + 1) → Fin 4) ℚ :=
  if ((i : ℕ) + 1).bodd = c then opS ⟨i + 1, by omega⟩ else opD ⟨i, by omega⟩ ⟨i + 2, by omega⟩

/-- The representation of the Temperley-Lieb algebra with loop value `2` on colourings of the gaps. -/
def pottsRep (c : Bool) (n : ℕ) :
    TemperleyLieb ℚ 2 n →ₐ[ℚ] Matrix (Fin (n + 1) → Fin 4) (Fin (n + 1) → Fin 4) ℚ :=
  lift (pot c n)
    (fun i => by rw [pot]; split_ifs; exacts [opS_mul_self _, opD_mul_self _ _])
    (fun {i j} h => by
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      simp only at h
      rcases h with rfl | rfl
      · have hp : ((i + 1 : ℕ) + 1).bodd = !(i + 1 : ℕ).bodd := Nat.bodd_succ _
        simp only [pot, hp]
        by_cases hc : (i + 1 : ℕ).bodd = c
        · have hc' : ¬ (!(i + 1 : ℕ).bodd) = c := by rw [hc]; cases c <;> simp
          simp only [hc]
          rw [← hc]; simp only [Bool.not_eq_eq_eq_not, Bool.eq_not_self, ite_false]
          exact opSDS (by simp [Fin.ext_iff])
        · have hc' : (!(i + 1 : ℕ).bodd) = c := by
            cases h : (i + 1 : ℕ).bodd <;> cases c <;> simp_all
          simp only [hc, hc', ite_true, ite_false]
          exact opDSD (by simp [Fin.ext_iff])
      · have hp : ((j + 1 : ℕ) + 1).bodd = !(j + 1 : ℕ).bodd := Nat.bodd_succ _
        simp only [pot, hp]
        by_cases hc : (j + 1 : ℕ).bodd = c
        · have hc' : ¬ (!(j + 1 : ℕ).bodd) = c := by rw [hc]; cases c <;> simp
          rw [ite_eq_right hc', ite_eq_left hc, opD_comm]
          exact opDSD (by simp [Fin.ext_iff])
        · have hc' : (!(j + 1 : ℕ).bodd) = c := by
            cases h : (j + 1 : ℕ).bodd <;> cases c <;> simp_all
          rw [ite_eq_left hc', ite_eq_right hc, opD_comm]
          exact opSDS (by simp only [ne_eq, Fin.ext_iff]; omega))
    (fun {i j} h => by
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      simp only at h
      simp only [pot]
      split_ifs
      · exact opS_comm (by simp [Fin.ext_iff]; omega)
      · exact opS_opD_comm (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      · exact (opS_opD_comm (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).symm
      · exact opD_mul_comm _ _ _ _)

theorem pottsRep_e (c : Bool) (n : ℕ) (i : Fin (n - 1)) : pottsRep c n (e 2 i) = pot c n i := by
  rw [pottsRep, lift_e]

/-- `extendLast` for colourings, with its type written out. -/
abbrev xc {m : ℕ} : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℚ →ₐ[ℚ]
    Matrix (Fin (m + 1) → Fin 4) (Fin (m + 1) → Fin 4) ℚ :=
  extendLast (α := fun _ : Fin (m + 1) => Fin 4)

theorem fun_eq_iff_last {m : ℕ} {T : Type*} (s u : Fin (m + 1) → T) :
    s = u ↔ s (Fin.last m) = u (Fin.last m) ∧ Fin.init s = Fin.init u := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self u, h1, h2]

theorem pot_castSucc (c : Bool) (n : ℕ) (i : Fin n) :
    pot c (n + 2) i.castSucc = xc (pot c (n + 1) i) := by
  ext s u
  rw [extendLast_apply, pot, pot]
  simp only [Fin.val_castSucc]
  split_ifs with hc hl hl
  · simp only [opS, of_apply]
    congr 1
    rw [Fin.forall_fin_succ']
    refine propext ⟨fun h l hl' => h.1 l (by simpa [Fin.ext_iff] using hl'),
      fun h => ⟨fun l hl' => h l (by simpa [Fin.ext_iff] using hl'), fun _ => hl⟩⟩
  · simp only [opS, of_apply]
    rw [ite_eq_right]
    intro h
    exact hl (h _ (by simp [Fin.ext_iff]; omega))
  · simp only [opD, of_apply, fun_eq_iff_last s u, hl, true_and]
    rfl
  · simp only [opD, of_apply]
    rw [ite_eq_right]
    rintro ⟨rfl, _⟩
    exact hl rfl

theorem pottsRep_strandIncl (c : Bool) (n : ℕ) (x : TemperleyLieb ℚ 2 (n + 1)) :
    pottsRep c (n + 2) (strandIncl x) = xc (pottsRep c (n + 1) x) := by
  have h : (pottsRep c (n + 2)).comp strandIncl = xc.comp (pottsRep c (n + 1)) :=
    hom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, strandIncl_e, pottsRep_e]
      exact pot_castSucc c n i
  exact DFunLike.congr_fun h x

/-- The representation never changes the colour of the last gap. -/
theorem pottsRep_last (c : Bool) (n : ℕ) (x : TemperleyLieb ℚ 2 (n + 1)) :
    ∀ s u : Fin (n + 2) → Fin 4, s (Fin.last _) ≠ u (Fin.last _) → pottsRep c (n + 1) x s u = 0 := by
  induction x using TemperleyLieb.induction with
  | e i =>
    intro s u h
    rw [pottsRep_e, pot]
    have hi : (i : ℕ) < n := i.2
    split_ifs
    · simp only [opS, of_apply]
      rw [ite_eq_right]
      intro H; exact h (H _ (by simp [Fin.ext_iff]; omega))
    · simp only [opD, of_apply]
      rw [ite_eq_right]
      rintro ⟨rfl, _⟩; exact h rfl
  | algebraMap r =>
    intro s u h
    have : s ≠ u := by rintro rfl; exact h rfl
    rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply, ite_eq_right this]
  | add x y hx hy => intro s u h; rw [map_add, Matrix.add_apply, hx s u h, hy s u h, add_zero]
  | mul x y hx hy =>
    intro s u h
    rw [map_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : s (Fin.last _) = v (Fin.last _)
    · rw [hy v u (by rwa [← hv]), mul_zero]
    · rw [hx s v hv, zero_mul]

theorem trace_xc {m : ℕ} (Y : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℚ) :
    trace (xc Y) = 4 * trace Y := by
  rw [trace, ← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Fin 4).sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, extendLast_apply, Fin.snocEquiv, Equiv.coe_fn_mk, ite_true,
    Fin.init_snoc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

theorem trace_mul_opD {m : ℕ} (Y : Matrix (Fin (m + 1) → Fin 4) (Fin (m + 1) → Fin 4) ℚ) (a : Fin (m + 1)) :
    trace (xc Y * opD a.castSucc (Fin.last (m + 1))) = 2 * trace Y := by
  rw [trace_mul_comm, trace, ← (Fin.snocEquiv fun _ : Fin (m + 2) ↦ Fin 4).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.diag_apply, opD_mul_apply, extendLast_apply, Fin.snocEquiv, Equiv.coe_fn_mk,
    ite_true, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  simp

theorem trace_mul_opS {m : ℕ} (Y : Matrix (Fin (m + 1) → Fin 4) (Fin (m + 1) → Fin 4) ℚ)
    (hY : ∀ s u : Fin (m + 1) → Fin 4, s (Fin.last _) ≠ u (Fin.last _) → Y s u = 0) :
    trace (xc Y * opS (Fin.last m).castSucc) = 2 * trace Y := by
  rw [trace_mul_comm, trace, ← (Fin.snocEquiv fun _ : Fin (m + 2) ↦ Fin 4).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ c : Fin 4, (opS (Fin.last m).castSucc * xc Y) (Fin.snoc s c : Fin (m + 2) → Fin 4)
      (Fin.snoc s c : Fin (m + 2) → Fin 4) = 1 / 2 * Y s s := by
    intro c
    rw [opS_mul_apply, Finset.sum_eq_single (s (Fin.last m))]
    · rw [← Fin.snoc_update, update_eq_self]
      simp [extendLast_apply]
    · intro b _ hb
      rw [← Fin.snoc_update, extendLast_apply]
      simp only [Fin.snoc_last, ite_true, Fin.init_snoc]
      exact hY _ _ (by simpa using hb)
    · simp
  simp only [Matrix.diag_apply, Fin.snocEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_congr rfl fun c _ => h c]
  simp; ring

/-- The trace of the representation, normalised. -/
def pottsTrace (c : Bool) (n : ℕ) : TemperleyLieb ℚ 2 n →ₗ[ℚ] ℚ :=
  ((1 / 2 : ℚ) ^ (n + 2)) • (traceLinearMap (Fin (n + 1) → Fin 4) ℚ ℚ ∘ₗ (pottsRep c n).toLinearMap)

theorem pottsTrace_apply (c : Bool) (n : ℕ) (x : TemperleyLieb ℚ 2 n) :
    pottsTrace c n x = (1 / 2 : ℚ) ^ (n + 2) * trace (pottsRep c n x) := rfl

theorem isMarkovTrace_pottsTrace (c : Bool) : IsMarkovTrace ℚ 2 (pottsTrace c) where
  map_one n := by
    rw [pottsTrace_apply, map_one, Matrix.trace_one]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow, pow_succ (1 / 2 : ℚ), pow_succ (1 / 2 : ℚ) n, pow_succ,
      one_div, inv_pow]
    field_simp
  map_mul_comm n x y := by simp only [pottsTrace_apply, map_mul]; rw [trace_mul_comm]
  map_strandIncl n x := by
    rw [pottsTrace_apply, pottsRep_strandIncl, trace_xc, pottsTrace_apply, pow_succ]; ring
  map_strandIncl_mul_e_last n x := by
    have h : trace (pottsRep c (n + 2) (strandIncl x * e 2 (Fin.last n))) =
        2 * trace (pottsRep c (n + 1) x) := by
      rw [map_mul, pottsRep_strandIncl, pottsRep_e, pot]
      split_ifs
      · exact trace_mul_opS _ (pottsRep_last c n x)
      · exact trace_mul_opD _ ⟨n, by omega⟩
    rw [pottsTrace_apply, h, pottsTrace_apply, pow_succ]; ring

end Weighted
