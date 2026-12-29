import PaperB.Main

/-!
# The number of Jones polynomials modulo 2 with exponents in an interval

`ncard_allowed` counts the allowed Laurent polynomials with all exponents in `[a, b]`. With the main
theorem this gives the lower bound of the corollary of the paper (`corollary_lower`). The upper bound
uses a theorem of Aiello, Baader and Ferretti, which is not proved here. It is an explicit hypothesis of
`corollary_count`.
-/

open Polynomial LaurentPolynomial

namespace PaperB

/-- Polynomials over the field with two elements. -/
abbrev F2X := Polynomial (ZMod 2)

/-- All exponents of `q` lie in `[a, b]`. -/
def InRange (a b : ℤ) (q : F2L) : Prop := ∀ k, q.coeff k ≠ 0 → a ≤ k ∧ k ≤ b

/-- The polynomial `f` as an ordinary polynomial. -/
noncomputable def fX : F2X := X ^ 8 + X ^ 6 + X ^ 2 + 1

theorem toLaurent_fX : toLaurent fX = f := by
  simp only [fX, f, map_add, map_one, toLaurent_X_pow]
  push_cast; ring

theorem fX_monic : fX.Monic := by unfold fX; monicity!

theorem fX_natDegree : fX.natDegree = 8 := by unfold fX; compute_degree!

theorem fX_degree : fX.degree = 8 := by
  rw [degree_eq_natDegree fX_monic.ne_zero, fX_natDegree]; rfl

/-- The polynomial `K` with `f = 1 + X K`. -/
noncomputable def kX : F2X := X + X ^ 5 + X ^ 7

theorem fX_eq : fX = 1 - X * kX := by
  rw [CharTwo.sub_eq_add, fX, kX]; ring

/-- A multiple of `f` in Laurent polynomials that is a polynomial of degree less than 8 is zero. -/
theorem eq_zero_of_mul {p : F2X} (hp : p.degree < 8) {h : F2L} (e : toLaurent p = f * h) :
    p = 0 := by
  obtain ⟨n, h', hh⟩ := exists_T_pow h
  have e1 : p * X ^ n = fX * h' := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, toLaurent_X_pow, e, hh, toLaurent_fX]; ring
  have hc : IsCoprime fX (X ^ n) := IsCoprime.pow_right ⟨1, kX, by rw [fX_eq]; ring⟩
  have hd : fX ∣ p := hc.dvd_of_dvd_mul_right ⟨h', e1⟩
  by_contra hne
  have := degree_le_of_dvd hd hne
  rw [fX_degree] at this
  exact absurd hp (not_lt.2 this)

/-- Division by `f` in Laurent polynomials. -/
theorem exists_rem (q : F2L) : ∃ p : F2X, p.degree < 8 ∧ ∃ h, q = toLaurent p + f * h := by
  obtain ⟨n, p', hp⟩ := exists_T_pow q
  obtain ⟨c, hc⟩ : fX ∣ 1 - (X * kX) ^ n := by rw [fX_eq]; exact one_sub_dvd_one_sub_pow _ _
  have hc' : 1 - T n * toLaurent kX ^ n = f * toLaurent c := by
    have := congrArg toLaurent hc
    rwa [map_sub, map_one, mul_pow, map_mul, map_mul, map_pow toLaurent kX, toLaurent_X_pow,
      toLaurent_fX] at this
  have hm := congrArg toLaurent (modByMonic_add_div (p' * kX ^ n) fX)
  rw [map_add, map_mul, map_mul, map_pow, toLaurent_fX, hp] at hm
  refine ⟨(p' * kX ^ n) %ₘ fX, ?_, q * toLaurent c + toLaurent ((p' * kX ^ n) /ₘ fX), ?_⟩
  · have := degree_modByMonic_lt (p' * kX ^ n) fX_monic
    rwa [fX_degree] at this
  · linear_combination q * hc' - hm

theorem coeff_toLaurent_nat (p : F2X) (n : ℕ) : (toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [← coeff_trunc, trunc_toLaurent]

theorem coeff_toLaurent_neg (p : F2X) {k : ℤ} (hk : k < 0) : (toLaurent p).coeff k = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨n, hn⟩
  have : (n : ℤ) = k := hn
  omega

/-- The Laurent polynomials with exponents in `[a, a + m]` are `t ^ a` times the polynomials of
degree at most `m`. -/
theorem inRange_iff (a : ℤ) (m : ℕ) (q : F2L) : InRange a (a + m) q ↔
    ∃ p ∈ degreeLT (ZMod 2) (m + 1), q = T a * toLaurent p := by
  constructor
  · intro h
    refine ⟨trunc (T (-a) * q), ?_, ?_⟩
    · rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro n hn
      rw [coeff_trunc, coeff_T_mul]
      by_contra hne
      have := (h _ hne).2
      omega
    · ext k
      rw [coeff_T_mul]
      rcases lt_or_ge k a with hk | hk
      · rw [coeff_toLaurent_neg _ (by omega)]
        by_contra hne
        exact absurd (h k hne).1 (not_le.2 hk)
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
        rw [hn, coeff_toLaurent_nat, coeff_trunc, coeff_T_mul]
        congr 1; omega
  · rintro ⟨p, hp, rfl⟩ k hk
    rw [coeff_T_mul] at hk
    rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
    rcases lt_or_ge k a with h | h
    · exact absurd (coeff_toLaurent_neg _ (by omega)) hk
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
      rw [hn, coeff_toLaurent_nat] at hk
      have : ¬ m + 1 ≤ n := fun h' => hk (hp n h')
      omega

/-- The eight reference polynomials as ordinary polynomials. -/
noncomputable def refX (i : Fin 8) : F2X := ∑ k ∈ (refExps i).toFinset, X ^ k

theorem toLaurent_refX (i : Fin 8) : toLaurent (refX i) = ref i := by
  rw [refX, map_sum, ref, ← List.sum_toFinset]
  · simp only [toLaurent_X_pow]
  · revert i; decide

theorem refX_degree (i : Fin 8) : (refX i).degree < 8 := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe 8)]
  intro k hk
  rw [degree_X_pow]
  have : ∀ i, ∀ k ∈ (refExps i).toFinset, k < 8 := by decide
  exact_mod_cast this i k hk

/-- The eight classes are different. -/
theorem ref_class {i j : Fin 8} {g : F2L} (h : ref i = ref j + f * g) : i = j := by
  have h1 : refX i - refX j = 0 := by
    apply eq_zero_of_mul (h := g)
    · exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (refX_degree i) (refX_degree j))
    · rw [map_sub, toLaurent_refX, toLaurent_refX, h]; ring
  have hc : ∀ i k, (refX i).coeff k = if k ∈ (refExps i).toFinset then 1 else 0 := by
    intro i k; rw [refX, Polynomial.finsetSum_coeff]; simp [coeff_X_pow]
  have h2 : (refExps i).toFinset = (refExps j).toFinset := by
    ext k
    have h3 := congrArg (fun p : F2X => p.coeff k) (sub_eq_zero.1 h1)
    simp only [hc] at h3
    by_cases h4 : k ∈ (refExps i).toFinset <;> by_cases h5 : k ∈ (refExps j).toFinset <;>
      simp only [h4, h5, if_true, if_false] at h3 ⊢
    · exact absurd h3 one_ne_zero
    · exact absurd h3 zero_ne_one
  have h6 : ∀ i j : Fin 8, (refExps i).toFinset = (refExps j).toFinset → i = j := by decide
  exact h6 i j h2

/-- The number of allowed polynomials, for an interval of length `m = n + 7`. -/
theorem ncard_allowed_aux (a : ℤ) (n : ℕ) :
    {q | Allowed q ∧ InRange a (a + ((n + 7 : ℕ) : ℤ)) q}.ncard = 2 ^ (n + 3) := by
  choose ρ hρ h hh using fun i => exists_rem (T (-a) * ref i)
  have hTa : (T a : F2L) * T (-a) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have hρ' : ∀ i, T a * toLaurent (ρ i) = ref i - T a * (f * h i) := by
    intro i; linear_combination (-(T a : F2L)) * hh i + ref i * hTa
  let Ψ : Fin 8 × degreeLT (ZMod 2) n → F2L := fun x => T a * toLaurent (ρ x.1 + fX * x.2.1)
  have hinj : Function.Injective Ψ := by
    rintro ⟨i, g⟩ ⟨j, g'⟩ e
    have e1 : ρ i + fX * g.1 = ρ j + fX * g'.1 :=
      Polynomial.toLaurent_injective ((isUnit_T a).mul_left_cancel e)
    have e2 := div_modByMonic_unique g.1 (ρ i) fX_monic ⟨rfl, by rw [fX_degree]; exact hρ i⟩
    have e3 := div_modByMonic_unique g'.1 (ρ j) fX_monic ⟨rfl, by rw [fX_degree]; exact hρ j⟩
    rw [e1] at e2
    have e4 : ρ i = ρ j := e2.2.symm.trans e3.2
    have e5 : g.1 = g'.1 := e2.1.symm.trans e3.1
    have e6 : i = j := by
      apply ref_class (g := T a * h i - T a * h j)
      have := hρ' i
      rw [e4, hρ' j] at this
      linear_combination -this
    exact Prod.ext e6 (Subtype.ext e5)
  have hrange : {q | Allowed q ∧ InRange a (a + ((n + 7 : ℕ) : ℤ)) q} = Set.range Ψ := by
    ext q
    rw [Set.mem_setOf_eq, Set.mem_range, inRange_iff]
    constructor
    · rintro ⟨⟨i, g, hq⟩, p, hp, hq'⟩
      have hm := modByMonic_add_div p fX
      have h1 : p %ₘ fX - ρ i = 0 := by
        apply eq_zero_of_mul (h := h i + T (-a) * g - toLaurent (p /ₘ fX))
        · have h2 := congrArg toLaurent hm
          rw [map_add, map_mul, toLaurent_fX] at h2
          rw [map_sub]
          linear_combination h2 + hh i - toLaurent p * hTa - T (-a) * hq' + T (-a) * hq
        · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ (hρ i))
          have := degree_modByMonic_lt p fX_monic
          rwa [fX_degree] at this
      refine ⟨(i, ⟨p /ₘ fX, ?_⟩), ?_⟩
      · rw [mem_degreeLT] at hp ⊢
        by_cases h0 : p /ₘ fX = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
        · have h3 : fX.degree ≤ p.degree := by
            by_contra hlt
            exact h0 ((divByMonic_eq_zero_iff fX_monic).2 (not_le.1 hlt))
          have hp0 : p ≠ 0 := by rintro rfl; exact h0 (zero_divByMonic _)
          have h4 : p.natDegree < n + 7 + 1 := (natDegree_lt_iff_degree_lt hp0).2 hp
          have h5 := natDegree_le_natDegree h3
          rw [fX_natDegree] at h5
          have h6 := natDegree_divByMonic p fX_monic
          rw [fX_natDegree] at h6
          exact (natDegree_lt_iff_degree_lt h0).1 (by omega)
      · change T a * toLaurent (ρ i + fX * (p /ₘ fX)) = q
        rw [← sub_eq_zero.1 h1, hm, hq']
    · rintro ⟨⟨i, g⟩, rfl⟩
      refine ⟨⟨i, T a * toLaurent g.1 - T a * h i, ?_⟩, ρ i + fX * g.1, ?_, rfl⟩
      · change T a * toLaurent (ρ i + fX * g.1) = _
        rw [map_add, map_mul, toLaurent_fX, mul_add, hρ' i]; ring
      · rw [mem_degreeLT]
        refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_lt_of_le (hρ i) ?_
          exact_mod_cast (by omega : 8 ≤ n + 7 + 1)
        · by_cases h0 : g.1 = 0
          · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have h1 := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 g.2)
            have h2 : (fX * g.1).natDegree = 8 + g.1.natDegree := by
              rw [fX_monic.natDegree_mul' h0, fX_natDegree]
            exact (natDegree_lt_iff_degree_lt (mul_ne_zero fX_monic.ne_zero h0)).1 (by omega)
  rw [hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_prod,
    Nat.card_congr (degreeLTEquiv (ZMod 2) n).toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_add]
  ring

/-- **The number of allowed polynomials with exponents in `[a, b]` is `2 ^ (b - a - 4)`**, if
`b - a ≥ 7`. -/
theorem ncard_allowed {a b : ℤ} (hab : 7 ≤ b - a) :
    {q | Allowed q ∧ InRange a b q}.ncard = 2 ^ (b - a - 4).toNat := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab)
  have h := ncard_allowed_aux a n
  rw [show a + ((n + 7 : ℕ) : ℤ) = b by push_cast; omega] at h
  rw [h]; congr 1; omega

theorem finite_inRange (a b : ℤ) : {q | InRange a b q}.Finite := by
  rcases lt_or_ge b a with h | h
  · refine (Set.finite_singleton (0 : F2L)).subset fun q hq => ?_
    rw [Set.mem_singleton_iff]
    ext k
    by_contra hne
    have := hq k hne
    omega
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have : Finite (degreeLT (ZMod 2) (m + 1)) := Finite.of_equiv _ (degreeLTEquiv _ _).symm.toEquiv
    refine (Set.finite_range fun p : degreeLT (ZMod 2) (m + 1) =>
      (T a * toLaurent p.1 : F2L)).subset fun q hq => ?_
    rw [show b = a + m by omega] at hq
    obtain ⟨p, hp, e⟩ := (inRange_iff a m q).1 hq
    exact ⟨⟨p, hp⟩, e.symm⟩

/-- **At least `2 ^ (b - a - 4)` Laurent polynomials with exponents in `[a, b]` are reductions modulo 2
of Jones polynomials of knots**, if `b - a ≥ 7`. This is the new part of the corollary of the paper. -/
theorem corollary_lower {a b : ℤ} (hab : 7 ≤ b - a) :
    2 ^ (b - a - 4).toNat ≤ {q | IsReduction q ∧ InRange a b q}.ncard := by
  rw [← ncard_allowed hab]
  exact Set.ncard_le_ncard (fun q hq => ⟨main_theorem hq.1, hq.2⟩)
    ((finite_inRange a b).subset fun q hq => hq.2)

/-- **The corollary of the paper.** The hypothesis `abf` is the theorem of Aiello, Baader and Ferretti
modulo 2: only allowed polynomials occur. It is not proved here. -/
theorem corollary_count (abf : ∀ q, IsReduction q → Allowed q) {a b : ℤ} (hab : 7 ≤ b - a) :
    {q | IsReduction q ∧ InRange a b q}.ncard = 2 ^ (b - a - 4).toNat := by
  rw [← ncard_allowed hab]
  congr 1
  ext q
  exact ⟨fun h => ⟨abf q h.1, h.2⟩, fun h => ⟨main_theorem h.1, h.2⟩⟩

end PaperB
