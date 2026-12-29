import JonesFitting.Words

/-!
# Several conjugates in front of a braid

For the product `P = γ_1 ⋯ γ_r` of conjugates of letters the Burau matrix is the identity plus a matrix of
rank `r`. If the vectors of the `γ_j` pair with `r` fixed colourings in an invertible way, then all sums over
crossings of the word are known up to one factor, the determinant of `1 - D₀ P B`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory

set_option autoImplicit false

namespace JonesFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The data of a conjugate of a letter. -/
abbrev Conj (n : ℕ) := BraidWord (n + 1) × Fin (n + 1 - 1)

/-- The product of the words of several conjugates. -/
def prodW : {r : ℕ} → (Fin r → Conj n) → BraidWord (n + 1)
  | 0, _ => []
  | _ + 1, γ => conjW (γ 0).1 (γ 0).2 1 ++ prodW fun j => γ j.succ

/-- The column vectors of several conjugates. -/
def VV (R : Type*) [CommRing R] {r : ℕ} (γ : Fin r → Conj n) : Matrix (Fin (n + 1)) (Fin r) R :=
  Matrix.of fun k j => vv R (γ j).1 (γ j).2 k

/-- The row vectors of several conjugates. -/
def OO (R : Type*) [CommRing R] {r : ℕ} (γ : Fin r → Conj n) : Matrix (Fin r) (Fin (n + 1)) R :=
  Matrix.of fun j k => oo R (γ j).1 (γ j).2 k

/-- The values of the form on the vectors of several conjugates and several colourings. -/
def HH {r : ℕ} (γ : Fin r → Conj n) (a : Fin r → ℕ → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun j k => ht (γ j).1 (γ j).2 (a k)

theorem OO_mul_YY {r : ℕ} (γ : Fin r → Conj n) (a : Fin r → ℕ → R) : OO R γ * YY n a = HH γ a := by
  ext j k; exact oo_col _ _ _

theorem KK_mul_VV {r : ℕ} (γ : Fin r → Conj n) (a : Fin r → ℕ → R) :
    KK n a * VV R γ = -(HH γ a)ᵀ := by
  ext k j; rw [KK_mul_apply]; exact kap_vv _ _ _

theorem burau_prodW {r : ℕ} (γ : Fin r → Conj n) : ∃ L : Matrix (Fin r) (Fin r) R, L.det = 1 ∧
    toR R (burauInt (prodW γ)) = 1 + VV R γ * (L * OO R γ) := by
  induction r with
  | zero =>
    refine ⟨1, det_one, ?_⟩
    have h : VV R γ * ((1 : Matrix (Fin 0) (Fin 0) R) * OO R γ) = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [h, add_zero, prodW, burauInt_nil, toR_one]
  | succ r ih =>
    obtain ⟨L, hL, h⟩ := ih fun j => γ j.succ
    set V' := VV R fun j => γ j.succ with hV'
    set O' := OO R fun j => γ j.succ with hO'
    set c : Fin r → R := oo R (γ 0).1 (γ 0).2 ᵥ* V' with hc
    let L' : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
      Matrix.of (Fin.cons (Fin.cons 1 (c ᵥ* L)) fun i => Fin.cons 0 (L i))
    refine ⟨L', ?_, ?_⟩
    · rw [det_succ_column_zero, Fin.sum_univ_succ]
      have h0 : ∀ i : Fin r, L' i.succ 0 = 0 := fun i => rfl
      have h1 : L'.submatrix (Fin.succAbove 0) Fin.succ = L := by ext i j; simp [L']
      have h2 : L' 0 0 = 1 := rfl
      rw [h1, h2, hL, Finset.sum_eq_zero fun i _ => by rw [h0]; ring]
      simp
    · rw [prodW, burauInt_append', toR_mul, burau_conjW, h]
      have e : (1 + vecMulVec (vv R (γ 0).1 (γ 0).2) (oo R (γ 0).1 (γ 0).2)) * (1 + V' * (L * O')) =
          1 + V' * (L * O') + vecMulVec (vv R (γ 0).1 (γ 0).2)
            (oo R (γ 0).1 (γ 0).2 + c ᵥ* (L * O')) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, vecMulVec_mul,
          ← Matrix.vecMul_vecMul, vecMulVec_add]
      rw [e, add_assoc]
      congr 1
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply (M := VV R γ), Fin.sum_univ_succ, add_comm]
      congr 1
      · rw [vecMulVec_apply]
        refine congrArg₂ _ rfl ?_
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Pi.add_apply, ← Matrix.vecMul_vecMul]
        refine congrArg₂ _ ?_ rfl
        change _ = 1 * _; rw [one_mul]; rfl
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun s _ => congrArg₂ _ rfl ?_
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        have : L' s.succ 0 = 0 := rfl
        rw [this, zero_mul, zero_add]; rfl

theorem after_prodW {r : ℕ} (γ : Fin r → Conj n) {a : ℕ → R}
    (h : ∀ j, ht (γ j).1 (γ j).2 a = 0) : after (prodW γ) a = a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [prodW, after_append, after_conjW _ _ _ (by rw [h 0, mul_zero]), ih _ fun j => h j.succ]

theorem QQ_prodW {r : ℕ} (γ : Fin r → Conj n) (w : BraidWord (n + 1)) {a₁ a₂ a₃ a₄ : ℕ → R}
    (h₁ : ∀ j, ht (γ j).1 (γ j).2 a₁ = 0) (h₂ : ∀ j, ht (γ j).1 (γ j).2 a₂ = 0)
    (h₃ : ∀ j, ht (γ j).1 (γ j).2 a₃ = 0) (h₄ : ∀ j, ht (γ j).1 (γ j).2 a₄ = 0) :
    QQ (prodW γ ++ w) a₁ a₂ a₃ a₄ = QQ w a₁ a₂ a₃ a₄ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [prodW, List.append_assoc, QQ_conjW_one _ _ _ (h₁ 0) (h₂ 0) (h₃ 0) (h₄ 0),
      ih _ (fun j => h₁ j.succ) (fun j => h₂ j.succ) (fun j => h₃ j.succ) fun j => h₄ j.succ]

/-- **All perturbations of rank `r`** in terms of the one that belongs to `r` conjugates. -/
theorem det_frame {r : ℕ} {W : BraidWord (n + 1)} {a : Fin r → ℕ → R} (ha : Fix0 W a)
    (γ : Fin r → Conj n) (hH : IsUnit (HH γ a).det)
    (hM : IsUnit (MM (toR R (burauInt (prodW γ ++ W)))).det)
    (U : Matrix (Fin (n + 1)) (Fin r) R) (Ψ : Matrix (Fin r) (Fin (n + 1)) R) :
    (MM ((1 - U * Ψ) * toR R (burauInt W))).det * (HH γ a).det ^ 2 =
      (MM (toR R (burauInt (prodW γ ++ W)))).det * ((KK n a * U).det * (Ψ * YY n a).det) := by
  obtain ⟨L, hL, h⟩ := burau_prodW (R := R) γ
  have e : toR R (burauInt (prodW γ ++ W)) =
      (1 - VV R γ * (-(L * OO R γ))) * toR R (burauInt W) := by
    rw [burauInt_append', toR_mul, h, Matrix.mul_neg, sub_neg_eq_add]
  have h1 : (KK n a * VV R γ).det = (-1) ^ r * (HH γ a).det := by
    rw [KK_mul_VV, det_neg, det_transpose, Fintype.card_fin]
  have h2 : (-(L * OO R γ) * YY n a).det = (-1) ^ r * (HH γ a).det := by
    rw [Matrix.neg_mul, det_neg, Fintype.card_fin, Matrix.mul_assoc, OO_mul_YY, det_mul, hL, one_mul]
  have hu : IsUnit ((-1 : R) ^ r * (HH γ a).det) := (isUnit_one.neg.pow r).mul hH
  have := det_MM ha (VV R γ) (-(L * OO R γ)) (by rwa [← e]) (by rwa [h1]) (by rwa [h2]) U Ψ
  rw [h1, h2, ← e] at this
  rw [← this]
  have h3 : ((-1 : R) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  linear_combination (-(MM ((1 - U * Ψ) * toR R (burauInt W))).det * (HH γ a).det ^ 2) * h3

/-! ### The determinant is not zero over a field -/

theorem kap_burau_oneR (w : BraidWord (n + 1)) (z : Fin (n + 1) → R) :
    kap (oneR R) (toR R (burauInt w) *ᵥ z) = kap (oneR R) z := by rw [kap_burau, after_oneR]

theorem det_ne_zero_of_frame {F : Type*} [Field F] {r : ℕ} {W : BraidWord (n + 1)}
    {a : Fin r → ℕ → F} (ha : Fix0 W a)
    (hspan : ∀ z : Fin (n + 1) → F, toR F (burauInt W) *ᵥ z = z → z 0 = 0 → ∃ c, z = YY n a *ᵥ c)
    (γ : Fin r → Conj n) (hH : IsUnit (HH γ a).det) :
    (MM (toR F (burauInt (prodW γ ++ W)))).det ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hz
  set X := toR F (burauInt (prodW γ ++ W)) with hX
  have hc : ∀ k, z k = (if k = 0 then 0 else 1) * (X *ᵥ z) k := by
    intro k
    have := congrFun hz0 k
    rw [MM, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply, D₀,
      mulVec_diagonal, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  have h1 : z 0 = 0 := by simpa using hc 0
  -- the alternating sum does not change
  have h2 : X *ᵥ z = z := by
    have hs : ∀ k, k ≠ 0 → (X *ᵥ z) k = z k := fun k hk => by rw [hc k]; simp [hk]
    have ha := kap_burau_oneR (prodW γ ++ W) z
    rw [← hX, kap, kap, Fin.sum_univ_succ, Fin.sum_univ_succ] at ha
    have hr : ∀ k : Fin n, (X *ᵥ z) k.succ = z k.succ := fun k => hs _ (Fin.succ_ne_zero k)
    simp only [hr] at ha
    have h3 := add_right_cancel ha
    ext k
    by_cases hk : k = 0
    · subst hk; simpa [oneR] using h3
    · exact hs k hk
  obtain ⟨L, hL, h⟩ := burau_prodW (R := F) γ
  set y := toR F (burauInt W) *ᵥ z with hy
  set p := (L * OO F γ) *ᵥ y with hp
  have h4 : y + VV F γ *ᵥ p = z := by
    rw [← h2, hX, burauInt_append', toR_mul, h, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have h5 : (HH γ a)ᵀ *ᵥ p = 0 := by
    have h6 : KK n a *ᵥ y = KK n a *ᵥ z := by rw [hy, Matrix.mulVec_mulVec, KK_mul_B ha]
    have h7 := congrArg (KK n a *ᵥ ·) h4
    simp only [Matrix.mulVec_add, h6, Matrix.mulVec_mulVec, KK_mul_VV, Matrix.neg_mulVec] at h7
    exact neg_eq_zero.1 (add_eq_left.1 h7)
  have hinj : ∀ (M : Matrix (Fin r) (Fin r) F), IsUnit M.det → ∀ q, M *ᵥ q = 0 → q = 0 :=
    fun M hM q hq => Matrix.eq_zero_of_mulVec_eq_zero hM.ne_zero hq
  have h6 := hinj _ (by rwa [det_transpose]) p h5
  rw [h6, Matrix.mulVec_zero, add_zero] at h4
  obtain ⟨c, hc'⟩ := hspan z h4 h1
  have h7 : (L * HH γ a) *ᵥ c = 0 := by
    rw [← OO_mul_YY, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← hc']
    rw [hp, h4] at h6; exact h6
  rw [hc', hinj _ (by rw [det_mul, hL, one_mul]; exact hH) c h7, Matrix.mulVec_zero]

end JonesFitting
