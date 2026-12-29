import TauCeti.Algebra.TemperleyLieb.MarkovTrace

/-!
# The trace of a product of generators is a power of the loop value

Every product of the generators `e_i` of the Temperley-Lieb algebra is a power of the loop value `δ`
times a product that contains the last generator at most once. So every Markov trace of the product
is `δ ^ m`, with the same number `m` for all rings, all values of `δ` and all Markov traces.
-/

open TauCeti TauCeti.TemperleyLieb

namespace Weighted

/-- The generator `e_i` on `n + 1` strands, with `i < n`. -/
abbrev eg {R : Type*} [CommRing R] (δ : R) {n : ℕ} (i : Fin n) : TemperleyLieb R δ (n + 1) :=
  e (n := n + 1) δ i

/-- The product of the generators `e_i` with `i` in the list `w`, on `n + 1` strands. -/
def prodE {R : Type*} [CommRing R] (δ : R) {n : ℕ} (w : List (Fin n)) : TemperleyLieb R δ (n + 1) :=
  (w.map fun i => eg δ i).prod

section
variable {R : Type*} [CommRing R] (δ : R) {n : ℕ}

theorem prodE_nil : prodE δ ([] : List (Fin n)) = 1 := rfl

theorem prodE_append (u v : List (Fin n)) : prodE δ (u ++ v) = prodE δ u * prodE δ v := by
  simp [prodE]

theorem prodE_single (i : Fin n) : prodE δ [i] = eg δ i := by simp [prodE]

theorem strandIncl_prodE (u : List (Fin n)) :
    strandIncl (prodE δ u) = prodE δ (u.map Fin.castSucc) := by
  induction u with
  | nil => simp [prodE_nil]
  | cons i u ih =>
    have h : ∀ (m : ℕ) (j : Fin m) (v : List (Fin m)), prodE δ (j :: v) = eg δ j * prodE δ v :=
      fun m j v => by simp [prodE]
    rw [List.map_cons, h, h, map_mul, ih, strandIncl_e]
end

/-- A product of generators contains the last generator at most once, up to powers of `δ`. The data
`a`, `u`, `v` do not depend on the ring or on `δ`. -/
theorem prodE_normal (n : ℕ) : ∀ w : List (Fin (n + 1)),
    (∃ (a : ℕ) (u : List (Fin n)), ∀ (R : Type) [CommRing R] (δ : R),
      prodE δ w = δ ^ a • strandIncl (prodE δ u)) ∨
    (∃ (a : ℕ) (u v : List (Fin n)), ∀ (R : Type) [CommRing R] (δ : R),
      prodE δ w = δ ^ a • (strandIncl (prodE δ u) * eg δ (Fin.last n) * strandIncl (prodE δ v))) := by
  induction n with
  | zero =>
    intro w
    induction w using List.reverseRecOn with
    | nil => exact Or.inl ⟨0, [], fun R _ δ => by simp [prodE_nil]⟩
    | append_singleton w i ih =>
      have hi : i = Fin.last 0 := by ext; simp
      subst hi
      right
      rcases ih with ⟨a, u, h⟩ | ⟨a, u, v, h⟩
      · exact ⟨a, u, [], fun R _ δ => by
          rw [prodE_append, h, prodE_single, prodE_nil, map_one, mul_one, smul_mul_assoc]⟩
      · refine ⟨a + 1, u, [], fun R _ δ => ?_⟩
        have hv : v = [] := by cases v with | nil => rfl | cons j _ => exact j.elim0
        subst hv
        rw [prodE_append, h, prodE_single, prodE_nil, map_one, mul_one, smul_mul_assoc,
          mul_assoc, e_mul_self, mul_smul_comm, smul_smul, pow_succ]
  | succ n IH =>
    intro w
    induction w using List.reverseRecOn with
    | nil => exact Or.inl ⟨0, [], fun R _ δ => by simp [prodE_nil]⟩
    | append_singleton w i ih =>
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rcases ih with ⟨a, u, h⟩ | ⟨a, u, v, h⟩
        · exact Or.inl ⟨a, u ++ [j], fun R _ δ => by
            rw [prodE_append, h, prodE_single, prodE_append, map_mul, prodE_single, strandIncl_e,
              smul_mul_assoc]⟩
        · exact Or.inr ⟨a, u, v ++ [j], fun R _ δ => by
            rw [prodE_append, h, prodE_single, prodE_append, map_mul, prodE_single, strandIncl_e,
              smul_mul_assoc, mul_assoc, mul_assoc]⟩
      · right
        rcases ih with ⟨a, u, h⟩ | ⟨a, u, v, h⟩
        · exact ⟨a, u, [], fun R _ δ => by
            rw [prodE_append, h, prodE_single, prodE_nil, map_one, mul_one, smul_mul_assoc]⟩
        · rcases IH v with ⟨c, v', h'⟩ | ⟨c, v', v'', h'⟩
          · refine ⟨a + c + 1, u ++ v'.map Fin.castSucc, [], fun R _ δ => ?_⟩
            have hc := commute_e_last_strandIncl_strandIncl (prodE δ v')
            rw [prodE_append, h, h', prodE_single, prodE_nil, map_one, mul_one, map_smul,
              prodE_append, map_mul, ← strandIncl_prodE, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc, smul_smul, mul_assoc, mul_assoc, ← hc.eq, ← mul_assoc (eg δ _),
              e_mul_self, smul_mul_assoc, hc.eq, mul_smul_comm, smul_smul, ← mul_assoc,
              pow_succ, pow_add]
          · refine ⟨a + c, u ++ v'.map Fin.castSucc, v''.map Fin.castSucc, fun R _ δ => ?_⟩
            have hc := commute_e_last_strandIncl_strandIncl (prodE δ v')
            have hc' := commute_e_last_strandIncl_strandIncl (prodE δ v'')
            have hz : e δ (Fin.last (n + 1)) * eg δ (Fin.last n).castSucc * eg δ (Fin.last (n + 1)) =
                (eg δ (Fin.last (n + 1)) : TemperleyLieb R δ (n + 3)) :=
              e_mul_e_mul_e (Or.inr (by simp))
            rw [prodE_append, h, h', prodE_single, map_smul, prodE_append, map_mul, map_mul, map_mul,
              ← strandIncl_prodE, ← strandIncl_prodE, strandIncl_e, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc, smul_smul, ← pow_add]
            congr 1
            calc strandIncl (prodE δ u) * eg δ (Fin.last (n + 1)) *
                  (strandIncl (strandIncl (prodE δ v')) * eg δ (Fin.last n).castSucc *
                    strandIncl (strandIncl (prodE δ v''))) * eg δ (Fin.last (n + 1))
                = strandIncl (prodE δ u) * (eg δ (Fin.last (n + 1)) *
                  strandIncl (strandIncl (prodE δ v'))) * eg δ (Fin.last n).castSucc *
                    (strandIncl (strandIncl (prodE δ v'')) * eg δ (Fin.last (n + 1))) := by
                  simp only [mul_assoc]
              _ = strandIncl (prodE δ u) * strandIncl (strandIncl (prodE δ v')) *
                  (eg δ (Fin.last (n + 1)) * eg δ (Fin.last n).castSucc * eg δ (Fin.last (n + 1))) *
                    strandIncl (strandIncl (prodE δ v'')) := by
                  rw [hc.eq, ← hc'.eq]; simp only [mul_assoc]
              _ = _ := by rw [hz]

/-- **Every Markov trace of a product of generators is the same power of the loop value.** -/
theorem exists_trace_eq_pow (n : ℕ) : ∀ w : List (Fin n), ∃ m : ℕ, ∀ (R : Type) [CommRing R] (δ : R)
    (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R), IsMarkovTrace R δ tr →
      tr (n + 1) (prodE δ w) = δ ^ m := by
  induction n with
  | zero =>
    intro w
    have hw : w = [] := by cases w with | nil => rfl | cons j _ => exact j.elim0
    subst hw
    exact ⟨1, fun R _ δ tr h => h.map_one 1⟩
  | succ n ih =>
    intro w
    rcases prodE_normal n w with ⟨a, u, h⟩ | ⟨a, u, v, h⟩
    · obtain ⟨m, hm⟩ := ih u
      exact ⟨a + (1 + m), fun R _ δ tr htr => by
        rw [h, map_smul, htr.map_strandIncl, hm R δ tr htr, smul_eq_mul, pow_add, pow_add, pow_one]⟩
    · obtain ⟨m, hm⟩ := ih (v ++ u)
      exact ⟨a + m, fun R _ δ tr htr => by
        rw [h, map_smul, htr.map_mul_comm, ← mul_assoc, ← map_mul, htr.map_strandIncl_mul_e_last,
          ← prodE_append, hm R δ tr htr, smul_eq_mul, pow_add]⟩

end Weighted
