import JonesFitting.Weil

/-!
# The theorem of Lickorish and Millett for closed braids

The Temperley-Lieb generator `e_k` acts as a multiple of `1 + U u_k + U (-u_k)`. The Markov trace is
a multiple of the usual matrix trace. A braid `b` acts by a matrix `W b` with
`W b * U v = U (B v) * W b`, where `B` is the Burau matrix modulo `3`.
-/

open Matrix Finset TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory

namespace JonesFitting

variable {N : ℕ} {a : ℂˣ} (ha : Special a)

include ha in
theorem delta_sq : jonesDelta a * jonesDelta a = 3 := by
  have h := ha.root
  have h1 := a.mul_inv
  rw [jonesDelta_def]
  set A := (a : ℂ)
  set B := ((a⁻¹ : ℂˣ) : ℂ)
  have h12 : B ^ 12 = -1 := by linear_combination (B ^ 4 + 1) * h
  have h4 : A ^ 4 = -B ^ 8 := by
    have : A ^ 4 * B ^ 4 = 1 := by rw [← mul_pow, h1, one_pow]
    linear_combination (A ^ 4) * h12 - (B ^ 8) * this
  linear_combination h4 - h + 2 * (A * B + 1) * h1

include ha in
theorem crossing_scalar : (a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) * (jonesDelta a / 3) =
    ((a⁻¹ : ℂˣ) : ℂ) * (jonesDelta a / 3) * chi ha 2 := by
  have h := ha.root
  have h1 := a.mul_inv
  rw [chi_two, om3, jonesDelta_def]
  set A := (a : ℂ)
  set B := ((a⁻¹ : ℂˣ) : ℂ)
  have h12 : B ^ 12 = -1 := by linear_combination (B ^ 4 + 1) * h
  have hA : A = -B ^ 11 := by linear_combination A * h12 - (B ^ 11) * h1
  linear_combination (2 * hA + B ^ 7 * h1 - B ^ 3 * h) / 3 - (1 - B ^ 8) / 3 * A * h1

/-- `1 + U u + U (-u)`. -/
noncomputable def S (u : Fin N → ZMod 3) : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ :=
  1 + U ha u + U ha (-u)

theorem three_smul_vec (u : Fin N → ZMod 3) : u + u = -u := by
  ext j
  have : (3 : ZMod 3) = 0 := rfl
  simp only [Pi.add_apply, Pi.neg_apply]
  linear_combination u j * this

theorem U_mul_self (u : Fin N → ZMod 3) : U ha u * U ha u = U ha (-u) := by
  rw [U_mul, om_self, neg_zero, AddChar.map_zero_eq_one, one_smul, three_smul_vec]

theorem U_mul_neg (u : Fin N → ZMod 3) : U ha u * U ha (-u) = 1 := by
  rw [U_mul, om_neg_right, om_self, neg_zero, neg_zero, AddChar.map_zero_eq_one, one_smul,
    add_neg_cancel, U_zero]

theorem U_neg_mul (u : Fin N → ZMod 3) : U ha (-u) * U ha u = 1 := by
  simpa using U_mul_neg ha (-u)

theorem S_mul_U (u : Fin N → ZMod 3) : S ha u * U ha u = S ha u := by
  rw [S, add_mul, add_mul, one_mul, U_mul_self, U_neg_mul]; abel

theorem S_mul_U_neg (u : Fin N → ZMod 3) : S ha u * U ha (-u) = S ha u := by
  have h := U_mul_self ha (-u)
  rw [neg_neg] at h
  rw [S, add_mul, add_mul, one_mul, U_mul_neg, h]; abel

theorem S_mul_S (u : Fin N → ZMod 3) : S ha u * S ha u = (3 : ℂ) • S ha u := by
  change S ha u * (1 + U ha u + U ha (-u)) = _
  rw [mul_add, mul_add, mul_one, S_mul_U, S_mul_U_neg]
  module

theorem S_mul_U_mul_S (u w : Fin N → ZMod 3) (h : om u w ≠ 0) :
    S ha u * U ha w * S ha u = 0 := by
  have h1 : U ha w * S ha u =
      U ha w + chi ha (-om u w) • (U ha u * U ha w) + chi ha (om u w) • (U ha (-u) * U ha w) := by
    rw [S, mul_add, mul_add, mul_one, U_comm ha u w, U_comm ha (-u) w, om_neg_left, neg_neg]
  rw [mul_assoc, h1, mul_add, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    S_mul_U, S_mul_U_neg]
  have h2 : (1 : ℂ) + chi ha (-om u w) + chi ha (om u w) = 0 := by
    have h3 := om3_root ha
    have h4 : om u w = 1 ∨ om u w = 2 := by
      revert h; generalize om u w = k; revert k; decide
    rcases h4 with h4 | h4 <;> rw [h4]
    · rw [show (-1 : ZMod 3) = 2 from rfl, chi_one, chi_two]; linear_combination h3
    · rw [show (-2 : ZMod 3) = 1 from rfl, chi_one, chi_two]; linear_combination h3
  linear_combination (norm := module) h2 • (S ha u * U ha w)

theorem S_mul_S_mul_S (u w : Fin N → ZMod 3) (h : om u w ≠ 0) :
    S ha u * S ha w * S ha u = (3 : ℂ) • S ha u := by
  rw [S.eq_def ha w, mul_add, mul_add, add_mul, add_mul, mul_one, S_mul_U_mul_S ha u w h,
    S_mul_U_mul_S ha u (-w) (by rw [om_neg_right]; exact neg_ne_zero.2 h), S_mul_S, add_zero,
    add_zero]

theorem U_comm_of_zero (v w : Fin N → ZMod 3) (h : om v w = 0) :
    U ha w * U ha v = U ha v * U ha w := by
  rw [U_comm, h, neg_zero, AddChar.map_zero_eq_one, one_smul]

theorem S_comm (u w : Fin N → ZMod 3) (h : om u w = 0) : S ha u * S ha w = S ha w * S ha u := by
  have h1 := U_comm_of_zero ha u w h
  have h2 := U_comm_of_zero ha u (-w) (by rw [om_neg_right, h, neg_zero])
  have h3 := U_comm_of_zero ha (-u) w (by rw [om_neg_left, h, neg_zero])
  have h4 := U_comm_of_zero ha (-u) (-w) (by rw [om_neg_left, om_neg_right, h, neg_zero, neg_zero])
  simp only [S, mul_add, add_mul, mul_one, one_mul, h1, h2, h3, h4]
  abel

/-! ### The representation -/

theorem uv_apply {R : Type*} [CommRing R] {k j : ℕ} (hj : j < N) :
    uv R N k ⟨j, hj⟩ = if j = k ∨ j = k + 1 then 1 else 0 := rfl

theorem om_uv_uv_adj {i j : ℕ} (hi : i + 1 < N) (hj : j + 1 < N) (h : i + 1 = j ∨ j + 1 = i) :
    om (uv (ZMod 3) N i) (uv (ZMod 3) N j) ≠ 0 := by
  rw [om_uv hi, uv_apply, uv_apply]
  rcases h with rfl | rfl
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; decide
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; decide

theorem om_uv_uv_far {i j : ℕ} (hi : i + 1 < N) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    om (uv (ZMod 3) N i) (uv (ZMod 3) N j) = 0 := by
  rw [om_uv hi, uv_apply, uv_apply]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

/-- The representation of the Temperley-Lieb algebra on `n ≤ N` strands. -/
noncomputable def rho (n : ℕ) (hn : n ≤ N) : TemperleyLieb ℂ (jonesDelta a) n →ₐ[ℂ]
    Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ :=
  lift (fun i => (jonesDelta a / 3) • S ha (uv (ZMod 3) N i))
    (fun i => by
      rw [smul_mul_smul_comm, S_mul_S, smul_smul, smul_smul]; congr 1; ring)
    (fun {i j} h => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm,
        S_mul_S_mul_S ha _ _ (om_uv_uv_adj (by omega) (by omega) h), smul_smul]
      congr 1
      linear_combination (jonesDelta a / 9) * delta_sq ha)
    (fun {i j} h => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, S_comm ha _ _ (om_uv_uv_far (by omega) h)])

theorem rho_e (n : ℕ) (hn : n ≤ N) (i : Fin (n - 1)) :
    rho ha n hn (e (jonesDelta a) i) = (jonesDelta a / 3) • S ha (uv (ZMod 3) N i) :=
  lift_e _ _ _ _ i

theorem rho_strandIncl (n : ℕ) (hn : n + 2 ≤ N) (x : TemperleyLieb ℂ (jonesDelta a) (n + 1)) :
    rho ha (n + 2) hn (strandIncl x) = rho ha (n + 1) (by omega) x := by
  have : (rho ha (n + 2) hn).comp strandIncl = rho ha (n + 1) (by omega) :=
    hom_ext fun i => by
      rw [AlgHom.comp_apply, strandIncl_e, rho_e]
      exact rho_e ha (n + 2) hn _
  exact AlgHom.congr_fun this x

/-- The image of the representation is spanned by the `U v` with `v` in a group containing the
vectors `u_i`. -/
theorem rho_mem_span (P : AddSubgroup (Fin N → ZMod 3)) (n : ℕ) (hn : n ≤ N)
    (hP : ∀ i : Fin (n - 1), uv (ZMod 3) N i ∈ P) (y : TemperleyLieb ℂ (jonesDelta a) n) :
    rho ha n hn y ∈ Submodule.span ℂ ((U ha) '' (P : Set (Fin N → ZMod 3))) := by
  have h1 : (1 : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ) ∈
      Submodule.span ℂ ((U ha) '' (P : Set (Fin N → ZMod 3))) :=
    Submodule.subset_span ⟨0, P.zero_mem, U_zero ha⟩
  induction y using TemperleyLieb.induction with
  | e i =>
    rw [rho_e]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ h1 ?_) ?_)
    · exact Submodule.subset_span ⟨_, hP i, rfl⟩
    · exact Submodule.subset_span ⟨_, P.neg_mem (hP i), rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ h1
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mul x y hx hy =>
    rw [map_mul]
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine (Submodule.span_le.2 ?_) this
    rintro _ ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    simp only [U_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, P.add_mem hv hw, rfl⟩)

/-- The vectors that vanish after place `n`. -/
def lowVec (N n : ℕ) : AddSubgroup (Fin N → ZMod 3) where
  carrier := {v | ∀ j : Fin N, n < (j : ℕ) → v j = 0}
  add_mem' hv hw j hj := by simp [hv j hj, hw j hj]
  zero_mem' j _ := rfl
  neg_mem' hv j hj := by simp [hv j hj]

theorem trace_mul_S (n : ℕ) (hn : n + 2 ≤ N) (X : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ)
    (hX : X ∈ Submodule.span ℂ ((U ha) '' (lowVec N n : Set (Fin N → ZMod 3)))) :
    trace (X * S ha (uv (ZMod 3) N n)) = trace X := by
  induction hX using Submodule.span_induction with
  | mem X h =>
    obtain ⟨v, hv, rfl⟩ := h
    have h0 : v ⟨n + 1, by omega⟩ = 0 := hv _ (by simp)
    rw [S, mul_add, mul_add, mul_one, U_mul, U_mul, trace_add, trace_add, trace_smul, trace_smul,
      trace_U ha (v + _), trace_U ha (v + _), ite_eq_right, ite_eq_right]
    · simp
    · intro h
      have := congrFun h ⟨n + 1, by omega⟩
      simp [h0, uv_apply] at this
    · intro h
      have := congrFun h ⟨n + 1, by omega⟩
      simp [h0, uv_apply] at this
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, trace_add, trace_add, hx, hy]
  | smul r x _ hx => rw [smul_mul_assoc, trace_smul, trace_smul, hx]

/-- The Markov trace is a multiple of the matrix trace of the representation. -/
theorem markov_eq_trace : ∀ (n : ℕ) (hn : n + 1 ≤ N) (y : TemperleyLieb ℂ (jonesDelta a) (n + 1)),
    3 ^ N * markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) y =
      jonesDelta a ^ (n + 1) * trace (rho ha (n + 1) hn y) := by
  intro n
  induction n with
  | zero =>
    intro hn y
    have hy : y = algebraMap ℂ _ (aug y) := by
      rw [← algEquivOfLeOne_apply (jonesDelta a) le_rfl y,
        ← algEquivOfLeOne_symm_apply (jonesDelta a) le_rfl, AlgEquiv.symm_apply_apply]
    rw [hy, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, markovTrace_one, trace_smul, trace_one]
    simp; ring
  | succ n ih =>
    intro hn y
    have hn' : n + 1 ≤ N := by omega
    have hy : y ∈ (⊤ : Submodule ℂ (TemperleyLieb ℂ (jonesDelta a) (n + 2))) := Submodule.mem_top
    rw [← span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top n] at hy
    induction hy using Submodule.span_induction with
    | mem s hs =>
      rcases hs with ⟨x, rfl⟩ | ⟨⟨x, z⟩, rfl⟩
      · rw [markovTrace_strandIncl, rho_strandIncl, mul_left_comm, ih hn']; ring
      · have h1 : markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
            (strandIncl x * e (jonesDelta a) (Fin.last n) * strandIncl z) =
            markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) (z * x) := by
          rw [markovTrace_mul_comm, ← mul_assoc, ← map_mul, markovTrace_strandIncl_mul_e_last]
        have h2 : rho ha (n + 2) hn (e (jonesDelta a) (Fin.last n)) =
            (jonesDelta a / 3) • S ha (uv (ZMod 3) N n) := rho_e ha (n + 2) hn (Fin.last n)
        have h3 : trace (rho ha (n + 2) hn
            (strandIncl x * e (jonesDelta a) (Fin.last n) * strandIncl z)) =
            jonesDelta a / 3 * trace (rho ha (n + 1) hn' (z * x)) := by
          rw [map_mul, map_mul, trace_mul_comm, ← mul_assoc, rho_strandIncl, rho_strandIncl, h2,
            ← map_mul, mul_smul_comm, trace_smul, smul_eq_mul]
          rw [trace_mul_S ha n hn _ (rho_mem_span ha (lowVec N n) (n + 1) hn' ?_ _)]
          intro i j hj
          have hi : (i : ℕ) < n := i.2
          simp only [uv]
          rw [ite_eq_right (by omega)]
        rw [h1, ih hn', h3]
        have := delta_sq ha
        linear_combination (-jonesDelta a ^ (n + 1) * trace (rho ha (n + 1) hn' (z * x)) / 3)
          * this
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, map_add, trace_add, mul_add, mul_add, hx, hz]
    | smul r x _ hx =>
      rw [map_smul, map_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, hx,
        mul_left_comm]

/-! ### Braids -/

/-- The matrix by which a braid acts. -/
noncomputable def W (b : BraidGroup N) : Matrix (Fin N → ZMod 3) (Fin N → ZMod 3) ℂ :=
  rho ha N le_rfl (jones N a b : TemperleyLieb ℂ (jonesDelta a) N)

theorem W_one : W ha (1 : BraidGroup N) = 1 := by simp [W]

theorem W_mul (b c : BraidGroup N) : W ha (b * c) = W ha b * W ha c := by simp [W]

theorem W_mul_inv (b : BraidGroup N) : W ha b * W ha b⁻¹ = 1 := by
  rw [← W_mul, mul_inv_cancel, W_one]

theorem W_inv_mul (b : BraidGroup N) : W ha b⁻¹ * W ha b = 1 := by
  rw [← W_mul, inv_mul_cancel, W_one]

theorem W_sigma (i : Fin (N - 1)) : W ha (BraidGroup.sigma i) =
    (a : ℂ) • 1 + (((a⁻¹ : ℂˣ) : ℂ) * (jonesDelta a / 3)) • S ha (uv (ZMod 3) N i) := by
  rw [W, jones_sigma, jonesUnit_val, crossing_def, map_add, map_smul, map_smul, map_one, rho_e,
    smul_smul]

theorem W_sigma_inv (i : Fin (N - 1)) : W ha (BraidGroup.sigma i)⁻¹ =
    ((a⁻¹ : ℂˣ) : ℂ) • 1 + ((a : ℂ) * (jonesDelta a / 3)) • S ha (uv (ZMod 3) N i) := by
  rw [W, map_inv, jones_sigma, jonesUnit_inv_val, crossing_def, map_add, map_smul, map_smul,
    map_one, rho_e, smul_smul]

theorem crossing_mul_U (u v : Fin N → ZMod 3) :
    ((a : ℂ) • 1 + (((a⁻¹ : ℂˣ) : ℂ) * (jonesDelta a / 3)) • S ha u) * U ha v =
      U ha (v + om u v • u) *
        ((a : ℂ) • 1 + (((a⁻¹ : ℂˣ) : ℂ) * (jonesDelta a / 3)) • S ha u) := by
  have hc := crossing_scalar ha
  set q := ((a⁻¹ : ℂˣ) : ℂ) * (jonesDelta a / 3)
  have e1 : ∀ k : ZMod 3, om u v = k → om (v + k • u) u = -k := fun k hk => by
    rw [om_add_left, om_smul_left, om_self, om_skew, hk]; ring
  have e2 : ∀ k : ZMod 3, om u v = k → om (v + k • u) (-u) = k := fun k hk => by
    rw [om_neg_right, e1 k hk, neg_neg]
  have h3 : (3 : ZMod 3) = 0 := rfl
  have key : ∀ k : ZMod 3, om u v = k →
      ((a : ℂ) • 1 + q • S ha u) * U ha v = U ha (v + k • u) * ((a : ℂ) • 1 + q • S ha u) := by
    intro k hk
    rw [S, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul,
      mul_one, add_mul, add_mul, one_mul, mul_add, mul_add, mul_one, U_mul, U_mul, U_mul, U_mul,
      e1 k hk, e2 k hk, om_neg_left, hk, neg_neg]
    have h012 : k = 0 ∨ k = 1 ∨ k = 2 := by clear hk; revert k; decide
    rcases h012 with rfl | rfl | rfl
    · simp only [zero_smul, add_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
      rw [add_comm u, add_comm (-u)]
    · simp only [one_smul]
      have e3 : v + u + u = -u + v := by
        ext j; simp only [Pi.add_apply, Pi.neg_apply]; linear_combination u j * h3
      have e4 : v + u + -u = v := by abel
      rw [e3, e4, add_comm u v, show (-1 : ZMod 3) = 2 from rfl]
      linear_combination (norm := module) hc • U ha v - hc • U ha (v + u)
    · have e3 : v + (2 : ZMod 3) • u + u = v := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination u j * h3
      have e4 : v + (2 : ZMod 3) • u + -u = u + v := by
        ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      have e5 : -u + v = v + (2 : ZMod 3) • u := by
        ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-u j) * h3
      rw [e3, e4, e5, show (-2 : ZMod 3) = 1 from rfl]
      linear_combination (norm := module) hc • U ha v - hc • U ha (v + (2 : ZMod 3) • u)
  exact key _ rfl

/-- A braid moves the operators `U v` in the same way as its Burau matrix modulo `3`. -/
theorem W_mul_U (b : BraidGroup N) (v : Fin N → ZMod 3) :
    W ha b * U ha v = U ha (b3 b *ᵥ v) * W ha b := by
  revert v
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => intro v; rw [W_sigma, b3_sigma_mulVec, crossing_mul_U]
  | one => intro v; simp [W_one, b3_one]
  | mul b c hb hc =>
    intro v
    rw [W_mul, mul_assoc, hc, ← mul_assoc, hb, mul_assoc, b3_mul, Matrix.mulVec_mulVec]
  | inv b hb =>
    intro v
    have h := hb (b3 b⁻¹ *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← b3_mul, mul_inv_cancel, b3_one, Matrix.one_mulVec] at h
    calc W ha b⁻¹ * U ha v = W ha b⁻¹ * (U ha v * W ha b) * W ha b⁻¹ := by
          rw [mul_assoc, mul_assoc, W_mul_inv, mul_one]
      _ = _ := by rw [← h, ← mul_assoc, W_inv_mul, one_mul]

include ha in
theorem delta_star : star (jonesDelta a) = jonesDelta a := by
  have h1 := ha.conj
  have h2 : star ((a⁻¹ : ℂˣ) : ℂ) = a := by rw [← h1, star_star]
  rw [jonesDelta_def, star_neg, star_add, star_pow, star_pow, h1, h2, add_comm]

theorem S_star (u : Fin N → ZMod 3) : (S ha u)ᴴ = S ha u := by
  rw [S, conjTranspose_add, conjTranspose_add, conjTranspose_one, U_star, U_star, neg_neg]; abel

theorem W_star (b : BraidGroup N) : (W ha b)ᴴ = W ha b⁻¹ := by
  have h1 := ha.conj
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    have h2 : star ((a⁻¹ : ℂˣ) : ℂ) = a := by rw [← h1, star_star]
    have h3 : star (jonesDelta a / 3) = jonesDelta a / 3 := by
      rw [star_div₀, delta_star ha]; simp
    rw [W_sigma, W_sigma_inv, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, S_star,
      conjTranspose_one, star_mul', h1, h2, h3]
  | one => simp [W_one]
  | mul b c hb hc => rw [W_mul, conjTranspose_mul, hb, hc, _root_.mul_inv_rev, W_mul]
  | inv b hb => rw [← hb, conjTranspose_conjTranspose, inv_inv]

/-- The vectors with alternating sum zero. -/
def altZero (N : ℕ) : AddSubgroup (Fin (N + 1) → ZMod 3) where
  carrier := {v | ∑ j : Fin (N + 1), (-1) ^ (j : ℕ) * v j = 0}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_setOf_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *
    rw [hv, hw, add_zero]
  zero_mem' := by simp
  neg_mem' {v} hv := by
    simp only [Set.mem_setOf_eq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at *
    rw [hv, neg_zero]

/-- **Counting fixed vectors**: the product of the traces of a braid and its inverse. -/
theorem trace_W_mul_trace_W_inv (b : BraidGroup (N + 1)) :
    trace (W ha b) * trace (W ha b⁻¹) =
      3 ^ (N + 1) * (Fintype.card {z : Fin (N + 1) → ZMod 3 // b3 b *ᵥ z = z} : ℂ) := by
  have h1 : ∀ X ∈ Submodule.span ℂ ((U ha) '' (altZero N : Set (Fin (N + 1) → ZMod 3))),
      ∑ z, U ha z * X * U ha (-z) = trace X • 1 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X h => obtain ⟨v, hv, rfl⟩ := h; exact sum_conj_U ha v hv
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [mul_add, add_mul, Finset.sum_add_distrib, hx, hy, trace_add, add_smul]
    | smul r x _ hx =>
      simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, hx, trace_smul, smul_assoc]
  have h2 := h1 (W ha b) (rho_mem_span ha (altZero N) _ _ (fun i => by
    have hi : (i : ℕ) + 1 < N + 1 := by have := i.2; omega
    change ∑ j : Fin (N + 1), (-1) ^ (j : ℕ) * uv (ZMod 3) (N + 1) i j = 0
    rw [uv_eq hi]
    simp only [Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_succ]
    ring) _)
  have h3 : ∀ z, U ha z * W ha b * U ha (-z) * W ha b⁻¹ = U ha z * U ha (-(b3 b *ᵥ z)) := by
    intro z
    rw [mul_assoc (U ha z), W_mul_U, mul_assoc, mul_assoc, W_mul_inv, mul_one, Matrix.mulVec_neg]
  have h4 := congrArg (fun X => trace (X * W ha b⁻¹)) h2
  simp only [Finset.sum_mul, h3, trace_sum, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul] at h4
  rw [← h4, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [U_mul, trace_smul, trace_U]
  by_cases h : b3 b *ᵥ z = z
  · rw [h]; simp [om_neg_right, om_self]
  · rw [ite_eq_right (fun h' => h (add_neg_eq_zero.1 h').symm), ite_eq_right h]; simp

include ha in
/-- **The theorem of Lickorish and Millett for closed braids** (absolute value): three times
`|V(t)|²` is the number of vectors modulo `3` that the Burau matrix fixes. -/
theorem normSq_jones (n : ℕ) (w : BraidWord (n + 1)) :
    3 * ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (a⁻¹ ^ 2) w.closure.jonesPolynomial‖ ^ 2 =
      (Fintype.card {z : Fin (n + 1) → ZMod 3 // b3 w.toBraid *ᵥ z = z} : ℝ) := by
  have h1 := BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial a w
  rw [MarkovBraid.jonesTrace_def] at h1
  have h2 := markov_eq_trace ha n le_rfl
    (jones (n + 1) a w.toBraid : TemperleyLieb ℂ (jonesDelta a) (n + 1))
  have h3 := trace_W_mul_trace_W_inv ha w.toBraid
  set V := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (a⁻¹ ^ 2) w.closure.jonesPolynomial
  rw [← W_star, trace_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h3
  have h4 : ‖trace (W ha w.toBraid)‖ ^ 2 = 3 ^ (n + 1) *
      (Fintype.card {z : Fin (n + 1) → ZMod 3 // b3 w.toBraid *ᵥ z = z} : ℝ) := by
    exact_mod_cast h3
  set C : ℝ := (Fintype.card {z : Fin (n + 1) → ZMod 3 // b3 w.toBraid *ᵥ z = z} : ℝ) with hC
  have hd : ‖jonesDelta a‖ ^ 2 = 3 := by
    have := delta_sq ha
    have h5 := congrArg norm this
    rw [norm_mul, ← pow_two] at h5
    simpa using h5
  have hna : ‖(a : ℂ)‖ = 1 := by
    have h5 : (a : ℂ) * star (a : ℂ) = 1 := by rw [ha.conj, a.mul_inv]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h5
    have h6 : ‖(a : ℂ)‖ ^ 2 = 1 := by exact_mod_cast h5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h6
  have h5 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h1
  have h6 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h2
  change ‖(3 : ℂ) ^ (n + 1) * _‖ ^ 2 = ‖_ * trace (W ha w.toBraid)‖ ^ 2 at h6
  simp only [norm_mul, mul_pow, h4, hd, norm_pow] at h5 h6
  have h7 : ‖(((-a ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum
      (CoxeterMatrix.A (n + 1 - 1)) w.toBraid)) : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]
    simp [hna]
  rw [← h5]
  have h8 : ‖markovTrace (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
      (jones (n + 1) a w.toBraid : TemperleyLieb ℂ (jonesDelta a) (n + 1))‖ ^ 2 = C := by
    have h9 : (‖jonesDelta a‖ ^ (n + 1)) ^ 2 = 3 ^ (n + 1) := by
      rw [← pow_mul, mul_comm, pow_mul, hd]
    rw [h9] at h6
    simp only [Complex.norm_ofNat] at h6
    have h10 : ((3 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    refine mul_left_cancel₀ (mul_ne_zero h10 h10) ?_
    linear_combination h6
  rw [h8]
  have h11 := congrArg (fun x : ℝ => x ^ 2) h7
  simp only [one_pow] at h11
  exact (mul_eq_right₀ (by norm_num [h11] : (1 : ℝ) ≠ 0)).2 h11 |> fun _ => by rw [h11, one_mul]

end JonesFitting
