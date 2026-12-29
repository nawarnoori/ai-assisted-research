import JonesFitting.Regular
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Linear parts of odd elements and a normal form for a surjective point

A point is a family of odd elements `z g` of the Grassmann algebra `Gr K (Fin r)` over a field. If they
generate this algebra, there are linear coordinates such that, after an automorphism of the Grassmann
algebra, `r` of the values are the generators and the other values are arbitrary odd elements.
-/

open ExteriorAlgebra Module

namespace JonesFitting

variable {K : Type*} [Field K] {r : ℕ}

/-- The constant term. -/
noncomputable abbrev cst : Gr K (Fin r) →ₐ[K] K := algebraMapInv

/-- The linear part. -/
noncomputable def linp : Gr K (Fin r) →ₗ[K] (Fin r → K) :=
  LinearMap.pi fun i => cst.toLinearMap ∘ₗ
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (Fin r → K))) (LinearMap.proj i)

theorem cst_ι (v : Fin r → K) : cst (ι K v) = 0 := by simp [algebraMapInv]

theorem cst_hat (b : Gr K (Fin r)) : cst (hat b) = cst b := by
  have : cst.comp hat = (cst : Gr K (Fin r) →ₐ[K] K) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp [algebraMapInv]
  exact DFunLike.congr_fun this b

theorem linp_mul (a b : Gr K (Fin r)) : linp (a * b) = cst a • linp b + cst b • linp a := by
  funext i
  simp only [linp, LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := CliffordAlgebra.contractLeft_mul (Q := (0 : QuadraticForm K (Fin r → K)))
    (LinearMap.proj i) a b
  rw [h]
  have h2 := cst_hat a
  simp only [map_add]
  erw [map_mul, map_mul, h2]
  ring

theorem linp_algebraMap (c : K) : linp (algebraMap K (Gr K (Fin r)) c) = 0 := by
  funext i
  simp only [linp, LinearMap.pi_apply, LinearMap.comp_apply]
  erw [CliffordAlgebra.contractLeft_algebraMap]; simp

theorem linp_ι (v : Fin r → K) : linp (ι K v) = v := by
  funext i
  simp only [linp, LinearMap.pi_apply, LinearMap.comp_apply]
  erw [CliffordAlgebra.contractLeft_ι]
  simp

/-- An element is its constant term plus its linear part plus terms of degree at least two. -/
theorem sub_linear_mem_fil (b : Gr K (Fin r)) :
    b - algebraMap K _ (cst b) - ι K (linp b) ∈ fil K (Fin r → K) 2 := by
  induction b using CliffordAlgebra.left_induction with
  | algebraMap c =>
    change algebraMap K (Gr K (Fin r)) c - algebraMap K _ (cst (algebraMap K (Gr K (Fin r)) c)) -
      ι K (linp (algebraMap K (Gr K (Fin r)) c)) ∈ _
    rw [linp_algebraMap, AlgHom.commutes]; simp
  | add x y hx hy =>
    have e : x + y - algebraMap K _ (cst (x + y)) - ι K (linp (x + y)) =
        (x - algebraMap K _ (cst x) - ι K (linp x)) +
          (y - algebraMap K _ (cst y) - ι K (linp y)) := by
      simp only [map_add]; abel
    rw [e]; exact Submodule.add_mem _ hx hy
  | ι_mul x v hx =>
    change ι K v * x - algebraMap K _ (cst (ι K v * x)) - ι K (linp (ι K v * x)) ∈ _
    rw [linp_mul, linp_ι, map_mul, cst_ι, zero_mul, zero_smul, zero_add, map_zero, sub_zero,
      map_smul]
    have h3 : x - algebraMap K _ (cst x) ∈ fil K (Fin r → K) 1 := by
      have := Submodule.add_mem _ (fil_succ_le 1 hx) (ι_mem_fil (linp x))
      rwa [sub_add_cancel] at this
    have h4 := fil_mul_mem (ι_mem_fil v) h3
    rwa [mul_sub, ← Algebra.commutes, ← Algebra.smul_def] at h4

theorem cst_of_odd [CharZero K] {b : Gr K (Fin r)} (hb : hat b = -b) : cst b = 0 := by
  have h := cst_hat b
  rw [hb, map_neg] at h
  linear_combination (-1 / 2 : K) * h

theorem odd_sub_linear [CharZero K] {b : Gr K (Fin r)} (hb : hat b = -b) :
    b - ι K (linp b) ∈ fil K (Fin r → K) 2 := by
  have := sub_linear_mem_fil b
  rwa [cst_of_odd hb, map_zero, sub_zero] at this

/-- The value of a point at a linear combination of the generators. -/
noncomputable def lval {G : Type*} [Fintype G] (z : G → Gr K (Fin r)) :
    (G → K) →ₗ[K] Gr K (Fin r) := Fintype.linearCombination K z

theorem lval_apply {G : Type*} [Fintype G] (z : G → Gr K (Fin r)) (v : G → K) :
    lval z v = ∑ g, v g • z g := rfl

theorem hat_lval {G : Type*} [Fintype G] {z : G → Gr K (Fin r)} (hz : ∀ g, hat (z g) = -z g)
    (v : G → K) : hat (lval z v) = -lval z v := by
  simp [lval_apply, map_sum, hz]

/-- If the values of a point generate the Grassmann algebra, its linear part is onto. -/
theorem linp_surjective {G : Type*} [Fintype G] (z : G → Gr K (Fin r))
    (hz : Algebra.adjoin K (Set.range z) = ⊤) : Function.Surjective (linp ∘ₗ lval z) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  have h1 : ∀ b : Gr K (Fin r), linp b ∈ LinearMap.range (linp ∘ₗ lval z) := by
    intro b
    have hb : b ∈ Algebra.adjoin K (Set.range z) := by rw [hz]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      classical
      obtain ⟨g, rfl⟩ := hb
      exact ⟨Pi.single g 1, by simp [lval_apply, Pi.single_apply]⟩
    | algebraMap c => rw [linp_algebraMap]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mul a b _ _ ha hb =>
      rw [linp_mul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)
  intro v _
  rw [← linp_ι v]; exact h1 _

/-- **Normal form of a point.** There is a basis of the space of linear combinations of the
generators, with `r` vectors `inr i` and the other vectors `inl q`, and an automorphism `φ` of the
Grassmann algebra such that `φ ∘ z` has the value `gen1 i` at the vector `inr i`. -/
theorem exists_normal_form [CharZero K] {G : Type*} [Fintype G] {z : G → Gr K (Fin r)}
    (hodd : ∀ g, hat (z g) = -z g) (hz : Algebra.adjoin K (Set.range z) = ⊤) :
    ∃ (p : ℕ) (_ : p + r = Fintype.card G) (bb : Basis (Fin p ⊕ Fin r) K (G → K))
      (φ : Gr K (Fin r) →ₐ[K] Gr K (Fin r)),
      (∀ b, φ (hat b) = hat (φ b)) ∧ (∀ i, φ (lval z (bb (Sum.inr i))) = gen1 K i) := by
  classical
  have hsurj := linp_surjective z hz
  set ℓ := linp ∘ₗ lval z with hℓ
  obtain ⟨s, hs⟩ := ℓ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hs' : ∀ w, ℓ (s w) = w := fun w => DFunLike.congr_fun hs w
  have hdim := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fin_fun, finrank_fintype_fun_eq_card]
    at hdim
  let e : (LinearMap.ker ℓ × (Fin r → K)) ≃ₗ[K] (G → K) :=
    LinearEquiv.ofBijective ((LinearMap.ker ℓ).subtype.coprod s) ⟨by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨k, w⟩ h
      simp only [LinearMap.coprod_apply, Submodule.subtype_apply] at h
      have h1 := congrArg ℓ h
      rw [map_add, LinearMap.mem_ker.1 k.2, hs', zero_add, map_zero] at h1
      subst h1
      rw [map_zero, add_zero] at h
      exact Prod.ext (Subtype.ext h) rfl, fun v => ⟨(⟨v - s (ℓ v), by
        rw [LinearMap.mem_ker, map_sub, hs', sub_self]⟩, ℓ v), by simp⟩⟩
  let bb : Basis (Fin (finrank K (LinearMap.ker ℓ)) ⊕ Fin r) K (G → K) :=
    ((finBasis K (LinearMap.ker ℓ)).prod (Pi.basisFun K (Fin r))).map e
  have he : ∀ k w, e (k, w) = k + s w := fun _ _ => rfl
  have hbb : ∀ i, bb (Sum.inr i) = s (Pi.single i 1) := fun i => by simp [bb, he]
  let y : Fin r → Gr K (Fin r) := fun i => lval z (s (Pi.single i 1))
  have hy : ∀ i, hat (y i) = -y i := fun i => hat_lval hodd _
  have hy0 : ∀ i, y i * y i = 0 := by
    intro i
    have h := odd_anticomm (hy i) (hy i)
    have h2 : (2 : K) • (y i * y i) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; simp
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  let Z : Gr K (Fin r) →ₐ[K] Gr K (Fin r) :=
    grLift y (fun i j => odd_anticomm (hy i) (hy j)) hy0
  have hZ : ∀ i, Z (gen1 K i) = y i := fun i => grLift_gg _ _ _ i
  have hZs : Function.Surjective Z := by
    refine surjective_of_fil Z fun v => ⟨ι K v, ?_⟩
    have h1 : Z (ι K v) - ι K v = ∑ i, v i • (y i - ι K (linp (y i))) := by
      have h2 : ∀ i, linp (y i) = Pi.single i 1 := fun i => hs' _
      simp only [h2]
      conv_lhs => rw [ι_eq_sum v, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hZ, smul_sub]; rfl
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (odd_sub_linear (hy i))
  have hZi : Function.Injective Z :=
    (LinearMap.injective_iff_surjective (f := Z.toLinearMap)).2 hZs
  let Ze := AlgEquiv.ofBijective Z ⟨hZi, hZs⟩
  have hZh : ∀ b, Z (hat b) = hat (Z b) := by
    intro b
    have : Z.comp hat = hat.comp Z := by
      refine gr_hom_ext fun i => ?_
      simp [hZ, hy]
    exact DFunLike.congr_fun this b
  refine ⟨_, by omega, bb, Ze.symm.toAlgHom, fun b => ?_, fun i => ?_⟩
  · obtain ⟨a, rfl⟩ := hZs b
    have h1 : ∀ a, Ze.symm (Z a) = a := fun a => Ze.symm_apply_apply a
    change Ze.symm (hat (Z a)) = hat (Ze.symm (Z a))
    rw [← hZh, h1, h1]
  · rw [hbb]
    change Ze.symm (y i) = _
    rw [← hZ]; exact Ze.symm_apply_apply (gen1 K i)

end JonesFitting
