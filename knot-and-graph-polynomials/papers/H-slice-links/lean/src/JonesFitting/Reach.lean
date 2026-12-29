import JonesFitting.Moves

/-!
# Three-moves make the invariant factors divisible by `9`

Modulo `9` the Burau matrices of the products of conjugates of cubes are the matrices `1 + 3 M`, where
`M` runs over all combinations of the matrices `u_i om(u_k, ·) + u_k om(u_i, ·)`. With such a factor
the form `om (x, (1 - B) y)` on the vectors fixed modulo `3` can be made zero modulo `9`.
-/

open Matrix Finset TauCeti TauCeti.KnotTheory Module

namespace JonesFitting

variable {n : ℕ}

local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ

/-- The matrices `M` such that `1 + 3 M` is, modulo `9`, the Burau matrix of a product of
`3`-moves. -/
def reach (n : ℕ) : AddSubgroup (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) where
  carrier := {M | ∃ h ∈ moveGroup n, ∃ Z, bz h = 1 + (3 : ℤ) • M + (9 : ℤ) • Z}
  zero_mem' := ⟨1, (moveGroup n).one_mem, 0, by simp [bz_one]⟩
  add_mem' := by
    rintro M M' ⟨h, hh, Z, hZ⟩ ⟨h', hh', Z', hZ'⟩
    refine ⟨h * h', (moveGroup n).mul_mem hh hh',
      Z + Z' + M * M' + (3 : ℤ) • (M * Z') + (3 : ℤ) • (Z * M') + (9 : ℤ) • (Z * Z'), ?_⟩
    rw [bz_mul, hZ, hZ']
    simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm]
    module
  neg_mem' := by
    rintro M ⟨h, hh, Z, hZ⟩
    have h1 : bz h⁻¹ = 1 - (3 : ℤ) • (bz h⁻¹ * M) - (9 : ℤ) • (bz h⁻¹ * Z) := by
      have := bz_inv_mul h
      rw [hZ, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm] at this
      rw [← this]; module
    refine ⟨h⁻¹, (moveGroup n).inv_mem hh,
      bz h⁻¹ * M * M + (3 : ℤ) • (bz h⁻¹ * Z * M) - bz h⁻¹ * Z, ?_⟩
    have h2 : bz h⁻¹ * M = M - (3 : ℤ) • (bz h⁻¹ * M * M) - (9 : ℤ) • (bz h⁻¹ * Z * M) := by
      conv_lhs => rw [h1]
      simp only [sub_mul, one_mul, smul_mul_assoc]
    have h3 : bz h⁻¹ = 1 - (3 : ℤ) • (M - (3 : ℤ) • (bz h⁻¹ * M * M) -
        (9 : ℤ) • (bz h⁻¹ * Z * M)) - (9 : ℤ) • (bz h⁻¹ * Z) := by rw [← h2]; exact h1
    refine h3.trans ?_
    module

theorem reach_shift {M : Mat} (h : M ∈ reach n) (Y : Mat) : M + (3 : ℤ) • Y ∈ reach n := by
  obtain ⟨h, hh, Z, hZ⟩ := h
  exact ⟨h, hh, Z - Y, by rw [hZ]; module⟩

theorem mat_ext {A B : Mat} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.mulVec_injective (funext h)

/-- The matrix `y ↦ om (w, y) v`. -/
def DD (v w : Fin (n + 1) → ℤ) : Mat := Matrix.of fun i j => v i * om w (Pi.single j 1)

theorem DD_mulVec (v w y : Fin (n + 1) → ℤ) : DD v w *ᵥ y = om w y • v := by
  have h : om w y = ∑ j, om w (Pi.single j 1) * y j := by
    rw [om_skew w y, om, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [om_skew w, om_single, neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  ext i
  simp only [Matrix.mulVec, dotProduct, DD, of_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem DD_add_left (v v' w : Fin (n + 1) → ℤ) : DD (v + v') w = DD v w + DD v' w :=
  mat_ext fun y => by simp only [Matrix.add_mulVec, DD_mulVec, smul_add]

theorem DD_add_right (v w w' : Fin (n + 1) → ℤ) : DD v (w + w') = DD v w + DD v w' :=
  mat_ext fun y => by simp only [Matrix.add_mulVec, DD_mulVec, om_add_left, add_smul]

theorem DD_uv_mem (i : Fin (n + 1 - 1)) : DD (uv ℤ (n + 1) i) (uv ℤ (n + 1) i) ∈ reach n := by
  refine ⟨BraidGroup.sigma i ^ 3, Subgroup.subset_closure ⟨1, i, by simp⟩, 0, mat_ext fun y => ?_⟩
  have h := bz_conj_cube 1 i y
  rw [one_mul, inv_one, mul_one, bz_one, Matrix.one_mulVec] at h
  rw [h, smul_zero, add_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, DD_mulVec,
    smul_smul]

theorem DD_conj_mem {v : Fin (n + 1) → ℤ} (hv : DD v v ∈ reach n) (g : BraidGroup (n + 1)) :
    DD (bz g *ᵥ v) (bz g *ᵥ v) ∈ reach n := by
  obtain ⟨h, hh, Z, hZ⟩ := hv
  have hnormal : ∀ x ∈ moveGroup n, g * x * g⁻¹ ∈ moveGroup n := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, i, rfl⟩ := hx
      refine Subgroup.subset_closure ⟨g * k, i, ?_⟩
      rw [_root_.mul_inv_rev]; simp only [mul_assoc]
    | one => simpa using (moveGroup n).one_mem
    | mul x y _ _ hx hy =>
      have := (moveGroup n).mul_mem hx hy
      convert this using 1; simp only [mul_assoc, inv_mul_cancel_left]
    | inv x _ hx =>
      have := (moveGroup n).inv_mem hx
      convert this using 1; simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨g * h * g⁻¹, hnormal h hh, bz g * Z * bz g⁻¹, mat_ext fun y => ?_⟩
  have h1 : bz g *ᵥ (bz g⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, bz_mul_inv, Matrix.one_mulVec]
  have h2 : om v (bz g⁻¹ *ᵥ y) = om (bz g *ᵥ v) y := by rw [← om_bz g, h1]
  rw [bz_mul, bz_mul, hZ]
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, DD_mulVec, h1, h2]

/-- The sum `u_i + u_{i+1} + ⋯` of `m` consecutive vectors. -/
def qq (n i m : ℕ) : Fin (n + 1) → ℤ := ∑ l ∈ Finset.range m, uv ℤ (n + 1) (i + l)

theorem qq_succ (i m : ℕ) : qq n i (m + 1) = uv ℤ (n + 1) i + qq n (i + 1) m := by
  have h : ∀ l, i + 1 + l = i + (l + 1) := fun l => by ring
  simp only [qq, h, Finset.sum_range_succ', add_zero]
  exact add_comm _ _

theorem om_qq {i : ℕ} (hi : i + 1 < n + 1) (m : ℕ) :
    om (uv ℤ (n + 1) i) (qq n (i + 1) (m + 1)) = -1 := by
  induction m with
  | zero =>
    rw [qq, Finset.sum_range_one, om_uv hi, uv_apply, uv_apply, ite_eq_right (by omega),
      ite_eq_left (by omega)]; rfl
  | succ m ih =>
    rw [qq, Finset.sum_range_succ, ← qq, om_add_right, ih, om_uv hi, uv_apply, uv_apply,
      ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem bz_sigma_inv_mulVec (i : Fin (n + 1 - 1)) (y : Fin (n + 1) → ℤ) :
    bz (BraidGroup.sigma i)⁻¹ *ᵥ y = y - om (uv ℤ (n + 1) i) y • uv ℤ (n + 1) i := by
  have h : y = bz (BraidGroup.sigma i) *ᵥ (y - om (uv ℤ (n + 1) i) y • uv ℤ (n + 1) i) := by
    rw [bz_sigma_mulVec, sub_eq_add_neg, om_add_right, om_neg_right, om_smul_right, om_self]
    module
  conv_lhs => rw [h, Matrix.mulVec_mulVec, bz_inv_mul, Matrix.one_mulVec]

theorem DD_qq_mem : ∀ (m i : ℕ), i + m < n → DD (qq n i (m + 1)) (qq n i (m + 1)) ∈ reach n := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have := DD_uv_mem (n := n) ⟨i, by omega⟩
    simpa [qq] using this
  | succ m ih =>
    intro i hi
    have h := DD_conj_mem (ih (i + 1) (by omega)) (BraidGroup.sigma ⟨i, by omega⟩)⁻¹
    rw [bz_sigma_inv_mulVec] at h
    simp only [om_qq (n := n) (i := i) (by omega) m] at h
    rw [qq_succ]
    convert h using 2 <;> module

/-- The symmetric combination of two of the vectors `u_i`. -/
theorem DD_symm_mem_of_lt : ∀ (m i : ℕ), i + 1 + m < n →
    DD (uv ℤ (n + 1) i) (uv ℤ (n + 1) (i + 1 + m)) +
      DD (uv ℤ (n + 1) (i + 1 + m)) (uv ℤ (n + 1) i) ∈ reach n := by
  intro m i hi
  have key : ∀ m, i + m < n → DD (uv ℤ (n + 1) i) (qq n (i + 1) m) +
      DD (qq n (i + 1) m) (uv ℤ (n + 1) i) ∈ reach n := by
    intro m hm
    cases m with
    | zero =>
      have h0 : DD (uv ℤ (n + 1) i) (qq n (i + 1) 0) + DD (qq n (i + 1) 0) (uv ℤ (n + 1) i) = 0 :=
        mat_ext fun y => by
          rw [Matrix.add_mulVec, DD_mulVec, DD_mulVec]; simp [qq, om]
      rw [h0]; exact (reach n).zero_mem
    | succ m =>
      have h1 := DD_qq_mem (n := n) (m + 1) i (by omega)
      have h2 := DD_qq_mem (n := n) m (i + 1) (by omega)
      have h3 := DD_uv_mem (n := n) ⟨i, by omega⟩
      have h4 := (reach n).sub_mem ((reach n).sub_mem h1 h2) h3
      rw [qq_succ i (m + 1), DD_add_left, DD_add_right, DD_add_right] at h4
      convert h4 using 1
      simp only
      abel
  have h1 := (reach n).sub_mem (key (m + 1) (by omega)) (key m (by omega))
  have h2 : qq n (i + 1) (m + 1) = qq n (i + 1) m + uv ℤ (n + 1) (i + 1 + m) := by
    rw [qq, Finset.sum_range_succ, ← qq]
  rw [h2, DD_add_left, DD_add_right] at h1
  convert h1 using 1
  abel

theorem DD_symm_mem (i k : Fin n) : DD (uv ℤ (n + 1) i) (uv ℤ (n + 1) k) +
    DD (uv ℤ (n + 1) k) (uv ℤ (n + 1) i) ∈ reach n := by
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hm]; exact DD_symm_mem_of_lt m i (by omega)
  · rw [h]; exact (reach n).add_mem (DD_uv_mem (n := n) k) (DD_uv_mem (n := n) k)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hm, add_comm (DD _ _)]; exact DD_symm_mem_of_lt m k (by omega)

/-- Every combination with coefficients that are symmetric modulo `3` can be reached. -/
theorem symm_mem (s : Fin n → Fin n → ℤ) (hs : ∀ i k, (3 : ℤ) ∣ s i k - s k i) :
    ∑ i, ∑ k, s i k • DD (uv ℤ (n + 1) i) (uv ℤ (n + 1) k) ∈ reach n := by
  choose r hr using hs
  set M := ∑ i : Fin n, ∑ k : Fin n, s i k • DD (uv ℤ (n + 1) i) (uv ℤ (n + 1) k) with hM
  set M' := ∑ i : Fin n, ∑ k : Fin n, s i k • DD (uv ℤ (n + 1) k) (uv ℤ (n + 1) i) with hM'
  set Q := ∑ i : Fin n, ∑ k : Fin n, r i k • DD (uv ℤ (n + 1) i) (uv ℤ (n + 1) k)
  have h1 : M + M' ∈ reach n := by
    rw [hM, hM', ← Finset.sum_add_distrib]
    refine (reach n).sum_mem fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine (reach n).sum_mem fun k _ => ?_
    rw [← smul_add]
    exact (reach n).zsmul_mem (DD_symm_mem i k) _
  have h2 : M = M' + (3 : ℤ) • Q := by
    rw [hM, hM', Finset.sum_comm (f := fun i k : Fin n => s i k • DD (uv ℤ (n + 1) k) _),
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← hr, ← add_smul]; congr 1; ring
  have h3 := reach_shift ((reach n).add_mem h1 h1) (-M + (2 : ℤ) • Q)
  convert h3 using 1
  have h4 : M' = M - (3 : ℤ) • Q := by rw [h2]; module
  rw [h4]; module

/-! ### Making the form zero modulo `9` -/

/-- The integer vectors that a braid fixes modulo `3`. -/
def Fixed (b : BraidGroup (n + 1)) (x : Fin (n + 1) → ℤ) : Prop :=
  ∃ D : Fin (n + 1) → ℤ, x - bz b *ᵥ x = (3 : ℤ) • D

theorem dvd_of_cast_eq {x y : Fin (n + 1) → ℤ}
    (h : (fun i => (x i : ZMod 3)) = fun i => (y i : ZMod 3)) : ∃ z, x = y + (3 : ℤ) • z := by
  have : ∀ i, (3 : ℤ) ∣ x i - y i := fun i => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) 3).1 (by
      push_cast; rw [congrFun h i, sub_self])
    exact_mod_cast this
  choose z hz using this
  exact ⟨z, funext fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hz]; ring⟩

theorem fixed_iff {b : BraidGroup (n + 1)} {x : Fin (n + 1) → ℤ} :
    Fixed b x ↔ b3 b *ᵥ (fun i => (x i : ZMod 3)) = fun i => (x i : ZMod 3) := by
  rw [b3, map_mulVec_cast]
  constructor
  · rintro ⟨D, hD⟩
    ext i
    have := congrArg (Int.cast : ℤ → ZMod 3) (congrFun hD i)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    push_cast at this
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul, sub_eq_zero] at this
    exact this.symm
  · intro h
    obtain ⟨z, hz⟩ := dvd_of_cast_eq h.symm
    exact ⟨z, sub_eq_iff_eq_add'.2 hz⟩

theorem bz_one_vec (b : BraidGroup (n + 1)) : bz b *ᵥ (1 : Fin (n + 1) → ℤ) = 1 :=
  burau_mulVec_one _ b

/-- For a vector `x` fixed modulo `3`, the form `om (x, (1 - B) z)` is divisible by `3`. -/
theorem three_dvd_om {b : BraidGroup (n + 1)} {x : Fin (n + 1) → ℤ} (hx : Fixed b x)
    (z : Fin (n + 1) → ℤ) : (3 : ℤ) ∣ om x (z - bz b *ᵥ z) := by
  obtain ⟨D, hD⟩ := hx
  refine ⟨-om D (bz b *ᵥ z), ?_⟩
  have h1 := om_bz b x z
  have h2 : om (x - bz b *ᵥ x) (bz b *ᵥ z) = 3 * om D (bz b *ᵥ z) := by rw [hD, om_smul_left]
  rw [sub_eq_add_neg, om_add_left, om_neg_left, h1] at h2
  rw [sub_eq_add_neg, om_add_right, om_neg_right]
  linear_combination -h2

/-- Vectors `g_k`, fixed modulo `3`, such that every vector fixed modulo `3` is a combination of
them with the coefficients `x_k - x_{k+1}`, up to a constant vector. -/
theorem exists_frame (b : BraidGroup (n + 1)) : ∃ g : Fin n → Fin (n + 1) → ℤ, (∀ k, Fixed b (g k)) ∧
    ∀ x, Fixed b x → ∃ z, x = ∑ k : Fin n, om (uv ℤ (n + 1) k) x • g k +
      x (Fin.last n) • (1 : Fin (n + 1) → ℤ) + (3 : ℤ) • z := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let K := LinearMap.ker (b3 b - 1).mulVecLin
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective K.subtype (Submodule.ker_subtype K)
  have hπ' : ∀ (x : Fin (n + 1) → ZMod 3) (hx : x ∈ K), π x = ⟨x, hx⟩ := fun x hx =>
    LinearMap.congr_fun hπ ⟨x, hx⟩
  let f : Fin n → Fin (n + 1) → ZMod 3 := fun k j => if (j : ℕ) ≤ k then 1 else 0
  choose g hg using fun k => exists_lift (π (f k) : Fin (n + 1) → ZMod 3)
  refine ⟨g, fun k => fixed_iff.2 ?_, fun x hx => ?_⟩
  · rw [hg]; exact mem_fix.1 (π (f k)).2
  · refine dvd_of_cast_eq ?_
    set y : Fin (n + 1) → ZMod 3 := fun i => (x i : ZMod 3) with hy
    have hyK : y ∈ K := mem_fix.2 (fixed_iff.1 hx)
    have h1K : (1 : Fin (n + 1) → ZMod 3) ∈ K := by
      have := fixed_iff.1 (⟨0, by rw [bz_one_vec]; simp⟩ : Fixed b 1)
      have e : (fun i => (((1 : Fin (n + 1) → ℤ) i : ℤ) : ZMod 3)) = 1 := by funext i; simp
      rw [e] at this
      exact mem_fix.2 this
    -- summation by parts
    have key : y = ∑ k : Fin n, (y k.castSucc - y k.succ) • f k + y (Fin.last n) • 1 := by
      ext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, f,
        mul_ite, mul_zero]
      have hsum : ∀ (N : ℕ) (Y : Fin (N + 1) → ZMod 3) (j : Fin (N + 1)),
          Y j = (∑ k : Fin N, if (j : ℕ) ≤ k then Y k.castSucc - Y k.succ else 0) + Y (Fin.last N) := by
        intro N
        induction N with
        | zero => intro Y j; rw [Fin.eq_zero j]; simp
        | succ N ih =>
          intro Y j
          rw [Fin.sum_univ_castSucc]
          refine Fin.lastCases ?_ (fun j => ?_) j
          · rw [Finset.sum_eq_zero, ite_eq_right]
            · simp
            · simp
            · intro k _
              rw [ite_eq_right]
              have := k.2
              simp only [Fin.val_last, Fin.val_castSucc]; omega
          · have h := ih (fun i => Y i.castSucc) j
            simp only [Fin.val_castSucc, Fin.val_last] at h ⊢
            rw [ite_eq_left (by have := j.2; omega), h]
            simp only [Fin.succ_castSucc, Fin.succ_last]
            ring
      exact hsum n y j
    have h2 := congrArg (fun z => (π z : Fin (n + 1) → ZMod 3)) key
    simp only [hπ' y hyK, map_add, map_sum, map_smul, hπ' 1 h1K, Submodule.coe_add, Submodule.coe_sum,
      Submodule.coe_smul] at h2
    rw [h2]
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hg k, om_uv (by omega)]
    push_cast
    rfl

/-- **Raising the exponent**: after a product of `3`-moves the form `om (x, (1 - B) y)` is divisible
by `9` for all `x` and `y` fixed modulo `3`. -/
theorem exists_raise (b : BraidGroup (n + 1)) : ∃ h ∈ moveGroup n,
    ∀ x y, Fixed b x → Fixed b y → (9 : ℤ) ∣ om x (y - bz (h * b) *ᵥ y) := by
  obtain ⟨g, hg, hspan⟩ := exists_frame b
  choose D hD using hg
  let G : Fin n → Fin n → ℤ := fun i k => om (g i) (D k)
  have h3G : ∀ i k, 3 * G i k = om (g i) (g k - bz b *ᵥ g k) := fun i k => by
    rw [hD, om_smul_right]
  have hsymm : ∀ i k, (3 : ℤ) ∣ -G i k - -G k i := by
    intro i k
    refine ⟨-om (D i) (D k), ?_⟩
    have h1 : om (g i - bz b *ᵥ g i) (g k - bz b *ᵥ g k) = 9 * om (D i) (D k) := by
      rw [hD, hD, om_smul_left, om_smul_right]; ring
    have h2 := h3G i k
    have h3 := h3G k i
    have h4 := om_bz b (g i) (g k)
    simp only [sub_eq_add_neg, om_add_left, om_add_right, om_neg_left, om_neg_right] at h1 h2 h3
    rw [h4] at h1
    rw [om_skew (g k) (g i), om_skew (g k) (bz b *ᵥ g i)] at h3
    linarith
  obtain ⟨h, hh, Z, hZ⟩ := symm_mem (fun i k => -G i k) hsymm
  refine ⟨h, hh, fun x y hx hy => ?_⟩
  obtain ⟨zx, hzx⟩ := hspan x hx
  obtain ⟨zy, hzy⟩ := hspan y hy
  obtain ⟨Dy, hDy⟩ := hy
  set rx := fun k : Fin n => om (uv ℤ (n + 1) k) x with hrx
  set ry := fun k : Fin n => om (uv ℤ (n + 1) k) y with hry
  obtain ⟨p, hp⟩ := three_dvd_om hx zy
  have hsum_right : ∀ (v : Fin (n + 1) → ℤ) (s : Fin n → ℤ) (V : Fin n → Fin (n + 1) → ℤ),
      om v (∑ k, s k • V k) = ∑ k, s k * om v (V k) := by
    intro v s V
    let φ : (Fin (n + 1) → ℤ) →+ ℤ :=
      { toFun := om v, map_zero' := by simp [om], map_add' := om_add_right v }
    change φ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => om_smul_right _ _ _
  have hsum_left : ∀ (v : Fin (n + 1) → ℤ) (s : Fin n → ℤ) (V : Fin n → Fin (n + 1) → ℤ),
      om (∑ k, s k • V k) v = ∑ k, s k * om (V k) v := by
    intro v s V
    rw [om_skew, hsum_right, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [om_skew (V k)]; ring
  -- `y - B y` in terms of the frame
  have e1 : y - bz b *ᵥ y = (3 : ℤ) • ∑ k, ry k • D k + (3 : ℤ) • (zy - bz b *ᵥ zy) := by
    conv_lhs => rw [hzy]
    have : ∀ v : Fin (n + 1) → ℤ, bz b *ᵥ v = (bz b).mulVecLin v := fun _ => rfl
    simp only [this, map_add, map_sum, map_smul]
    simp only [← this, bz_one_vec]
    have e2 : ∀ k, bz b *ᵥ g k = g k - (3 : ℤ) • D k := fun k => by rw [← hD]; abel
    simp only [e2, smul_sub, Finset.sum_sub_distrib]
    have e3 : (3 : ℤ) • ∑ k, ry k • D k = ∑ k, ry k • (3 : ℤ) • D k := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [e3]; abel
  have h1D : ∀ k, om (1 : Fin (n + 1) → ℤ) (D k) = 0 := by
    intro k
    have h4 : om (1 : Fin (n + 1) → ℤ) (g k - bz b *ᵥ g k) = 0 := by
      have := om_bz b 1 (g k)
      rw [bz_one_vec] at this
      rw [sub_eq_add_neg, om_add_right, om_neg_right, this, add_neg_cancel]
    rw [hD, om_smul_right] at h4
    omega
  have e4 : ∀ k, om x (D k) = ∑ i, rx i * G i k + 3 * om zx (D k) := by
    intro k
    conv_lhs => rw [hzx]
    rw [om_add_left, om_add_left, hsum_left, om_smul_left, om_smul_left, h1D, mul_zero, add_zero]
  have e5 : om x (y - bz b *ᵥ y) =
      3 * ∑ k, ry k * ∑ i, rx i * G i k + 9 * (∑ k, ry k * om zx (D k) + p) := by
    rw [e1, om_add_right, om_smul_right, om_smul_right, hp, hsum_right]
    simp only [e4, mul_add, Finset.sum_add_distrib]
    have : ∑ k, ry k * (3 * om zx (D k)) = 3 * ∑ k, ry k * om zx (D k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  set M := ∑ i : Fin n, ∑ k : Fin n, -G i k • DD (uv ℤ (n + 1) i) (uv ℤ (n + 1) k) with hM
  have e6 : om x (M *ᵥ y) = ∑ k, ry k * ∑ i, rx i * G i k := by
    have : M *ᵥ y = ∑ i, (∑ k, -G i k * ry k) • uv ℤ (n + 1) i := by
      rw [hM, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.sum_mulVec, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mulVec, DD_mulVec, smul_smul]
    rw [this, hsum_right]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [om_skew x, hrx]; ring
  have e7 : y - bz (h * b) *ᵥ y = (y - bz b *ᵥ y) - (3 : ℤ) • (M *ᵥ y) +
      (9 : ℤ) • (M *ᵥ Dy - Z *ᵥ (bz b *ᵥ y)) := by
    have e8 : bz b *ᵥ y = y - (3 : ℤ) • Dy := by rw [← hDy]; abel
    rw [bz_mul, ← Matrix.mulVec_mulVec, hZ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    have e9 : M *ᵥ (bz b *ᵥ y) = M *ᵥ y - (3 : ℤ) • (M *ᵥ Dy) := by
      rw [e8, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [e9]; module
  rw [e7, om_add_right, sub_eq_add_neg (y - _), om_add_right, om_neg_right, om_smul_right,
    om_smul_right, e5, e6]
  exact ⟨∑ k, ry k * om zx (D k) + p + om x (M *ᵥ Dy - Z *ᵥ (bz b *ᵥ y)), by ring⟩

end JonesFitting
