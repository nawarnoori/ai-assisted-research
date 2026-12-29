import Mathlib

/-!
# Determinants of perturbations of a singular matrix

Let `M` be a square matrix with `M Y = 0` and `K M = 0`, where `Y` has `r` columns and `K` has `r`
rows, and suppose that one matrix `M + u' ψ'` with `r` columns `u'` and `r` rows `ψ'` is invertible.
Then `det (M + u ψ)` is, for all `u` and `ψ`, a constant times `det (K u) · det (ψ Y)`. This replaces
equation (43) of the paper; no normal form of `M` is needed.
-/

open Matrix

set_option autoImplicit false

namespace JonesFitting

variable {R : Type*} [CommRing R] {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι] [DecidableEq ι]

theorem det_swap_blocks :
    (fromBlocks 0 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R).det = 1 := by
  have h : (fromBlocks 0 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) =
      fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 * fromBlocks 1 1 0 1 := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_mul]
  simp

theorem det_corner_zero (A B C : Matrix ι ι R) :
    (fromBlocks A B C 0).det = (-B).det * C.det := by
  have h : fromBlocks A B C 0 * (fromBlocks 0 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) =
      fromBlocks (-B) A 0 C := by simp [fromBlocks_multiply]
  have h1 := congrArg det h
  rwa [det_mul, det_swap_blocks, mul_one, det_fromBlocks_zero₂₁] at h1

theorem det_perturb (M : Matrix N N R) (u' : Matrix N ι R) (ψ' : Matrix ι N R) (Y : Matrix N ι R)
    (K : Matrix ι N R) (hY : M * Y = 0) (hK : K * M = 0) (hM : IsUnit (M + u' * ψ').det)
    (hH : IsUnit (K * u').det) (hG : IsUnit (ψ' * Y).det) (u : Matrix N ι R) (ψ : Matrix ι N R) :
    (M + u * ψ).det * ((K * u').det * (ψ' * Y).det) =
      (M + u' * ψ').det * ((K * u).det * (ψ * Y).det) := by
  set M' := M + u' * ψ' with hM'
  set G := ψ' * Y with hGdef
  set H := K * u' with hHdef
  have h1 : M'⁻¹ * u' * G = Y := by
    have : M' * Y = u' * G := by rw [hM', Matrix.add_mul, hY, zero_add, Matrix.mul_assoc]
    rw [Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.one_mul]
  have h2 : H * (ψ' * M'⁻¹) = K := by
    have : K * M' = H * ψ' := by rw [hM', Matrix.mul_add, hK, zero_add, ← Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← this, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
  have h3 : M'⁻¹ * u' = Y * G⁻¹ := by
    rw [← h1, Matrix.mul_assoc _ G, mul_nonsing_inv _ hG, Matrix.mul_one]
  have h4 : ψ' * M'⁻¹ = H⁻¹ * K := by
    conv_rhs => rw [← h2]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hH, Matrix.one_mul]
  have h5 : M + u * ψ = M' * (1 + fromCols (M'⁻¹ * u) (-(M'⁻¹ * u')) * fromRows ψ ψ') := by
    rw [fromCols_mul_fromRows, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.one_mul, Matrix.one_mul, hM']
    abel
  have h6 : fromRows ψ ψ' * fromCols (M'⁻¹ * u) (-(M'⁻¹ * u')) =
      fromBlocks (ψ * (M'⁻¹ * u)) (-(ψ * Y * G⁻¹)) (H⁻¹ * (K * u)) (-1) := by
    rw [fromRows_mul_fromCols]
    congr 1
    · rw [Matrix.mul_neg, h3, ← Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc]
    · rw [Matrix.mul_neg, h3, ← Matrix.mul_assoc, ← hGdef, mul_nonsing_inv _ hG]
  have h7 : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) +
      fromBlocks (ψ * (M'⁻¹ * u)) (-(ψ * Y * G⁻¹)) (H⁻¹ * (K * u)) (-1) =
      fromBlocks (1 + ψ * (M'⁻¹ * u)) (-(ψ * Y * G⁻¹)) (H⁻¹ * (K * u)) 0 := by
    rw [← fromBlocks_one, fromBlocks_add]; simp
  rw [h5, det_mul, det_one_add_mul_comm, h6, h7, det_corner_zero, neg_neg, det_mul, det_mul]
  have e1 : G⁻¹.det * G.det = 1 := by rw [← det_mul, nonsing_inv_mul _ hG, det_one]
  have e2 : H⁻¹.det * H.det = 1 := by rw [← det_mul, nonsing_inv_mul _ hH, det_one]
  linear_combination (M'.det * (K * u).det * (ψ * Y).det * H⁻¹.det * H.det) * e1 +
    (M'.det * (K * u).det * (ψ * Y).det) * e2

end JonesFitting
