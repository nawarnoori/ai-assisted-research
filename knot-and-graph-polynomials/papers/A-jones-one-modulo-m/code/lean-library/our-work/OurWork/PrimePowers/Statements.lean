-- Paper A uses this for the statements that the paper says are proved in Lean. How to run it: see README.md of the paper folder.
/-
Knots whose Jones polynomial is 1 modulo a power of 2, 3 or 5: statements.  The proofs are in
`Proofs.lean`.
-/
import OurWork.Consequences.Statements

/-!
# From a modulus `m` to its multiples and powers, by connected sums

If `V = 1 + m U` and `p` divides `m`, then `V ^ p` is 1 modulo `m p`, and `V ^ p` is the Jones
polynomial of the connected sum of `p` copies of the knot.  With the knots for 2, 3 and 5 of
`OurWork/Certificates` this gives a knot for each power of 2, 3 and 5.
-/

open LaurentPolynomial

namespace OurWork

/-- The Jones polynomial of a knot has no power equal to 1 unless it is 1 itself. -/
theorem jonesPolynomial_pow_eq_one (J : Knot3) (n : ℕ) (hn : n ≠ 0)
    (h : J.jonesPolynomial ^ n = 1) :
    J.jonesPolynomial = 1 := by
  sorry

/-- If some knot has `V = 1` modulo `m` and `V ≠ 1`, and `p` divides `m`, then some knot has `V = 1`
modulo `m p` and `V ≠ 1`: the connected sum of `p` copies.  The divisor `p` need not be prime. -/
theorem exists_jones_one_mod_mul (m p : ℕ) (hp : p ∣ m)
    (h : ∃ J : Knot3, (∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1) :
    ∃ J : Knot3, (∀ j : ℤ, ((m * p : ℕ) : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- If some knot has `V = 1` modulo `m` and `V ≠ 1`, then for each `n ≥ 1` some knot has `V = 1`
modulo `m ^ n` and `V ≠ 1`. -/
theorem exists_jones_one_mod_pow (m : ℕ)
    (h : ∃ J : Knot3, (∀ j : ℤ, (m : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ J : Knot3, (∀ j : ℤ, ((m ^ n : ℕ) : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

/-- For each `p` in `{2, 3, 5}` and each `k ≥ 1` some knot has `V = 1` modulo `p ^ k` and `V ≠ 1`. -/
theorem exists_jones_one_mod_prime_pow (p : ℕ) (hp : p ∈ ({2, 3, 5} : Finset ℕ)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ J : Knot3, (∀ j : ℤ, ((p ^ k : ℕ) : ℤ) ∣ (J.jonesPolynomial - 1).coeff j) ∧ J.jonesPolynomial ≠ 1 := by
  sorry

end OurWork
