import JonesFitting.Tests

/-!
# Final statements without hypotheses on `H`, and the axioms used

`homologyModel w` is the explicit group `H` of the braid word `w`: the kernel of the alternating sum
on the cokernel of `B - 1`.
-/

open TauCeti Module

namespace JonesFitting

/-- **The main theorem for every closed braid**, with nothing assumed: the expansion exists, and in
every expansion the coefficient `c_j` lies in `Fitt_{2j}(H)`, is divisible by `p ^ (d_p - 2j)` for
every prime `p`, and vanishes for `2 j < rank H`. -/
theorem main_theorem {n : ℕ} (w : BraidWord (n + 1)) :
    (∃ m c, IsExpansion w.closure.jonesPolynomial m c) ∧
    ∀ m c, IsExpansion w.closure.jonesPolynomial m c →
      (∀ j, c.coeff j ∈ fittingIdeal ℤ (homologyModel w) (2 * j)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (j : ℕ), (p : ℤ) ^ (Module.finrank (ZMod p)
        (TensorProduct ℤ (ZMod p) (homologyModel w)) - 2 * j) ∣ c.coeff j) ∧
      (Polynomial.X : Polynomial ℤ) ^ ((Module.finrank ℤ (homologyModel w) + 1) / 2) ∣ c :=
  ⟨exists_isExpansion w, fun m c hV =>
    ⟨coeff_mem_fittingIdeal _ w (homologyModelEquiv w) m c hV,
      fun p _ => prime_pow_dvd_coeff _ w (homologyModelEquiv w) p m c hV,
      X_pow_dvd_of_rank _ w (homologyModelEquiv w) m c hV⟩⟩

end JonesFitting

open JonesFitting
#check @coeff_mem_minorIdeal
#check @coeff_mem_fittingIdeal
#check @prod_invariantFactors_dvd_coeff
#check @prime_pow_dvd_coeff
#check @X_pow_dvd_mod_prime
#check @X_pow_dvd_of_rank
#print axioms coeff_mem_minorIdeal
#print axioms coeff_mem_fittingIdeal
#print axioms prod_invariantFactors_dvd_coeff
#print axioms prime_pow_dvd_coeff
#print axioms X_pow_dvd_mod_prime
#print axioms X_pow_dvd_of_rank
#print axioms homologyModelEquiv
#print axioms exists_isExpansion
#print axioms main_theorem
#print axioms jones_hopf
#print axioms jones_trefoil
#print axioms trefoil_coeff
#print axioms torus44_coeff
