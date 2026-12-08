/-
Corollary `cor:everywindow` (explicit form), with `κ = 30`, `ε = 0.03` and `log log T₁ = 93L + 6`.

Proved here: the two-sided bound `23.47 L ≤ B ≤ 23.472 L`, the gap condition (every interval
`(t, t+δ]` with `t ≥ T₁` contains an ordinate) from the Riemann-von Mangoldt formula, the lower bound
for `θ'` and the bound for `S` under RH, which enter as hypotheses, the prefactor
`π ε²/(32 δ) ≥ 6.8·10⁻⁴ L`, and the final double-exponential form, including `L < 0.05` by
monotonicity of `λ`.
-/
import Mathlib
import WeilBounds.EveryWindow

namespace WeilBounds

open Real

/-- `T₁ = exp(exp(93L+6))`. -/
noncomputable def T1 (L : ℝ) : ℝ := Real.exp (Real.exp (93 * L + 6))

/-- `B = L + 2 e m/(κ T₁)` with `κ = 30`. -/
noncomputable def Bw (L m : ℝ) : ℝ := L + 2 * Real.exp 1 * m / (30 * T1 L)

theorem exp_six_ge : (400 : ℝ) ≤ Real.exp 6 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : (2.718 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
  rw [h6]; nlinarith

/-- `exp(93L+6) ≥ 400 (1 + 93 L)` for `L ≥ 0`. -/
theorem y_ge {L : ℝ} (hL : 0 ≤ L) : 400 * (1 + 93 * L) ≤ Real.exp (93 * L + 6) := by
  rw [Real.exp_add]
  have h1 : 1 + 93 * L ≤ Real.exp (93 * L) := by linarith [Real.add_one_le_exp (93 * L)]
  have h2 := exp_six_ge
  nlinarith [Real.exp_pos (93 * L)]

theorem T1_ge {L : ℝ} (hL : 0 ≤ L) : Real.exp (93 * L + 6) ^ 3 / 6 ≤ T1 L := by
  have h := Real.pow_div_factorial_le_exp _ (Real.exp_pos (93 * L + 6)).le 3
  simpa [T1, Nat.factorial] using h

theorem T1_one {L : ℝ} (hL : 0 ≤ L) : 400 ≤ T1 L := by
  have hy := y_ge hL
  have h := Real.add_one_le_exp (Real.exp (93 * L + 6))
  unfold T1; nlinarith

/-- `B ≥ 23.47 L`: the first term of `(eq:mchoice)` alone gives `2 e m/(30 T₁) ≥ 8 e (31/30) L`. -/
theorem B_lower {L δ m : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hm : mRHS L 30 (T1 L) δ 0.03 ≤ m) :
    23.47 * L ≤ Bw L m := by
  unfold mRHS at hm
  have hT := T1_one hL.le
  have h1 : 0 ≤ Real.log (2 * T1 L + δ) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log (1 / (0.03 : ℝ)) := Real.log_nonneg (by norm_num)
  have hm' : 124 * L * T1 L ≤ m := by nlinarith
  have he : (2.71828 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hTpos : 0 < 30 * T1 L := by linarith
  have key : 22.47 * L ≤ 2 * Real.exp 1 * m / (30 * T1 L) := by
    rw [le_div_iff₀ hTpos]
    have : 2 * Real.exp 1 * (124 * L * T1 L) ≤ 2 * Real.exp 1 * m :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    nlinarith [mul_pos hL (show 0 < T1 L by linarith)]
  unfold Bw; linarith

/-- `B ≤ 23.472 L` for `L ≥ 0.05`, when `m` is at most the right side of `(eq:mchoice)` plus `2`,
evaluated with some `0 < δ' ≤ 63` (this holds for the least even admissible `m`, since then
`m - 2` is not admissible and its `δ` is at most `π/L ≤ 63`). -/
theorem B_upper {L δ' m : ℝ} (hL : 0.05 ≤ L) (hδ' : 0 < δ') (hδ'63 : δ' ≤ 63)
    (hm : m ≤ mRHS L 30 (T1 L) δ' 0.03 + 2) :
    Bw L m ≤ 23.472 * L := by
  unfold mRHS at hm
  set y := Real.exp (93 * L + 6) with hydef
  set T := T1 L with hTdef
  have hL0 : 0 ≤ L := by linarith
  have hy := y_ge hL0
  have hy400 : 400 ≤ y := by nlinarith
  have hT3 : y ^ 3 / 6 ≤ T := T1_ge hL0
  have hT400 : 400 ≤ T := T1_one hL0
  have hTpos : 0 < T := by linarith
  have hlogT : Real.log T = y := by rw [hTdef, T1, Real.log_exp]
  -- the logarithmic terms
  have hl1 : Real.log (2 * T + δ') ≤ 2 + y := by
    have h3T : Real.log (3 * T) = Real.log 3 + y := by
      rw [Real.log_mul (by norm_num) hTpos.ne', hlogT]
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
    have : Real.log (2 * T + δ') ≤ Real.log (3 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hl2 : Real.log (1 + L) ≤ L := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + L by linarith); linarith
  have hl3 : Real.log (1 / (0.03 : ℝ)) ≤ 33 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / 0.03 by norm_num)
    have h : (1 : ℝ) / 0.03 - 1 ≤ 33 := by norm_num
    linarith
  have hLy : L ≤ y := by
    have := Real.add_one_le_exp (93 * L + 6); nlinarith
  have hm2 : m ≤ 124 * L * T + 3 * y := by nlinarith
  -- the error term `2 e (3y)/(30 T)` is below `0.0008 L`
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hsmall : 2 * Real.exp 1 * (3 * y) ≤ 0.0008 * L * (30 * T) := by
    -- `y/T ≤ 6/y² ≤ 6/160000`
    have hy2 : 160000 ≤ y ^ 2 := by nlinarith
    have hy3 : 160000 * y ≤ y ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hy2 (by linarith : (0:ℝ) ≤ y)]
    have hyT : 160000 * y ≤ 6 * T := by linarith
    nlinarith
  have hmain : 2 * Real.exp 1 * (124 * L * T) ≤ 22.4712 * L * (30 * T) := by
    have : 0 ≤ L * T := by positivity
    nlinarith
  have hB : 2 * Real.exp 1 * m / (30 * T) ≤ 22.472 * L := by
    rw [div_le_iff₀ (by linarith)]
    have : 2 * Real.exp 1 * m ≤ 2 * Real.exp 1 * (124 * L * T + 3 * y) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    nlinarith
  unfold Bw; rw [← hTdef]; linarith

/-- `δ = π (1-ε)/B` with `ε = 0.03` lies in `(0, 63]` when `B ≥ 23.47 L` and `L ≥ 0.05`. -/
theorem delta_bounds {L B : ℝ} (hL : 0.05 ≤ L) (hB : 23.47 * L ≤ B) :
    0 < π * (1 - 0.03) / B ∧ π * (1 - 0.03) / B ≤ 63 := by
  have hB0 : 0 < B := by nlinarith
  refine ⟨by have := Real.pi_pos; positivity, ?_⟩
  rw [div_le_iff₀ hB0]
  nlinarith [Real.pi_lt_four]

/-- The prefactor: `π ε² /(32 δ) ≥ 6.8·10⁻⁴ L` for `ε = 0.03`, `δ = π(1-ε)/B`, `B ≥ 23.47 L`. -/
theorem prefactor {L B : ℝ} (hL : 0 < L) (hB : 23.47 * L ≤ B) :
    6.8e-4 * L ≤ π * 0.03 ^ 2 / (32 * (π * (1 - 0.03) / B)) := by
  have hB0 : 0 < B := by nlinarith
  have hpi : 0 < π := Real.pi_pos
  have h : π * 0.03 ^ 2 / (32 * (π * (1 - 0.03) / B)) = 0.03 ^ 2 * B / (32 * (1 - 0.03)) := by
    field_simp
  rw [h, le_div_iff₀ (by norm_num)]
  nlinarith

/-! ### The gap condition -/

/-- The numerical heart of the gap condition: for `t ≥ T₁`, with `y = log t`, `ℓ = log log t`,
`(δ/π)(y/2 - 2) ℓ > 1.92 (y + 1)`, when `δ/π = 0.97/B`, `B ≤ 23.472 L`, `ℓ ≥ 93L+6` and
`y ≥ exp(93L+6)`. -/
theorem gap_numeric {L B y ℓ : ℝ} (hL : 0.05 ≤ L) (hB0 : 0 < B) (hB : B ≤ 23.472 * L)
    (hℓ : 93 * L + 6 ≤ ℓ) (hy : Real.exp (93 * L + 6) ≤ y) :
    1.92 * (y + 1) < 0.97 / B * (y / 2 - 2) * ℓ := by
  have hL0 : 0 ≤ L := by linarith
  have hy4 : 400 * (1 + 93 * L) ≤ y := le_trans (y_ge hL0) hy
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hB0]
  have hy2 : 0 ≤ y / 2 - 2 := by nlinarith
  have h1 : 0.97 * (y / 2 - 2) * (93 * L + 6) ≤ 0.97 * (y / 2 - 2) * ℓ := by
    apply mul_le_mul_of_nonneg_left hℓ; positivity
  have h2 : 1.92 * (y + 1) * B ≤ 1.92 * (y + 1) * (23.472 * L) := by
    apply mul_le_mul_of_nonneg_left hB; nlinarith
  nlinarith

/-- Every interval `(t, t+δ]` with `t ≥ T₁` contains an ordinate. The inputs are the
Riemann-von Mangoldt formula `N = θ/π + 1 + S`, the lower bound `θ'(u) ≥ ½ log(u/2π) - u⁻²` for
`u ≥ 10` (Stirling's series with remainder), the bound `|S(u)| ≤ 0.96 log u / log log u` for
`u ≥ 2π` under RH, and the fact that an increase of `N` on `(a, b]` means an ordinate there. -/
theorem gap_condition {L m : ℝ} (hL : 0.05 ≤ L)
    (hB : 23.47 * L ≤ Bw L m) (hBu : Bw L m ≤ 23.472 * L)
    (θ θ' S N : ℝ → ℝ) (Ord : Set ℝ)
    (hθd : ∀ u, 10 ≤ u → HasDerivAt θ (θ' u) u)
    (hθ' : ∀ u, 10 ≤ u → (1 / 2) * Real.log (u / (2 * π)) - u⁻¹ ^ 2 ≤ θ' u)
    (hS : ∀ u, 2 * π ≤ u → |S u| ≤ 0.96 * Real.log u / Real.log (Real.log u))
    (hN : ∀ u, N u = θ u / π + 1 + S u)
    (hcount : ∀ a b, N a < N b → ∃ γ ∈ Ord, a < γ ∧ γ ≤ b) :
    ∀ t, T1 L ≤ t → ∃ γ ∈ Ord, t < γ ∧ γ ≤ t + π * (1 - 0.03) / Bw L m := by
  intro t ht
  set B := Bw L m
  set δ := π * (1 - 0.03) / B with hδdef
  obtain ⟨hδ0, hδ63⟩ := delta_bounds hL hB
  have hL0 : 0 ≤ L := by linarith
  have hpi : 0 < π := Real.pi_pos
  have hpi4 : π < 4 := Real.pi_lt_four
  have hB0 : 0 < B := by nlinarith
  have hT400 := T1_one hL0
  have ht400 : 400 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set y := Real.log t with hydef
  have hyT : Real.exp (93 * L + 6) ≤ y := by
    have : Real.log (T1 L) ≤ Real.log t := Real.log_le_log (by linarith) ht
    rwa [T1, Real.log_exp] at this
  have hy400 : 400 ≤ y := le_trans (by nlinarith [y_ge hL0]) hyT
  have hy0 : 0 < y := by linarith
  set ℓ := Real.log y with hℓdef
  have hℓ : 93 * L + 6 ≤ ℓ := by
    have := Real.log_le_log (Real.exp_pos _) hyT
    rwa [Real.log_exp] at this
  have hℓ0 : 0 < ℓ := by nlinarith
  -- the increase of θ over `[t, t+δ]`
  set c := (1 / 2) * Real.log (t / (2 * π)) - t⁻¹ ^ 2 with hcdef
  have hθinc : δ * c ≤ θ (t + δ) - θ t := by
    have hcont : ContinuousOn θ (Set.Icc t (t + δ)) := fun u hu =>
      (hθd u (by linarith [hu.1])).continuousAt.continuousWithinAt
    have hderiv : ∀ u ∈ Set.Ioo t (t + δ), HasDerivAt θ (θ' u) u := fun u hu =>
      hθd u (by linarith [hu.1])
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope θ θ' (by linarith) hcont hderiv
    have hcξ : c ≤ θ' ξ := by
      have hξt : t ≤ ξ := hξ.1.le
      have h1 : Real.log (t / (2 * π)) ≤ Real.log (ξ / (2 * π)) :=
        Real.log_le_log (div_pos ht0 (by positivity)) (by gcongr)
      have h2 : ξ⁻¹ ^ 2 ≤ t⁻¹ ^ 2 := by
        have : ξ⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 hξt
        exact pow_le_pow_left₀ (inv_pos.mpr (by linarith)).le this 2
      have := hθ' ξ (by linarith)
      linarith
    rw [hξeq] at hcξ
    rw [le_div_iff₀ (by linarith)] at hcξ
    linarith [show (t + δ - t) = δ by ring]
  -- lower bound for `c`
  have hc : y / 2 - 2 ≤ c := by
    have h2pi : Real.log (2 * π) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith [Real.pi_lt_d2]
    have hlog : Real.log (t / (2 * π)) = y - Real.log (2 * π) :=
      Real.log_div ht0.ne' (by positivity)
    have hinv : t⁻¹ ^ 2 ≤ 1 := by
      have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [inv_pos.mpr ht0]
    rw [hcdef, hlog]; linarith
  -- the two values of `S`
  have hSt : |S t| ≤ 0.96 * y / ℓ := hS t (by linarith)
  have htδ : 0 < t + δ := by linarith
  have hytd : Real.log (t + δ) ≤ y + 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (t + δ) / t by positivity)
    rw [Real.log_div htδ.ne' ht0.ne'] at h
    have : (t + δ) / t - 1 ≤ 1 := by
      rw [div_sub_one ht0.ne', div_le_one ht0]; linarith
    linarith
  have hyy : y ≤ Real.log (t + δ) := Real.log_le_log ht0 (by linarith)
  have hℓℓ : ℓ ≤ Real.log (Real.log (t + δ)) := Real.log_le_log hy0 hyy
  have hStd : |S (t + δ)| ≤ 0.96 * (y + 1) / ℓ := by
    have h := hS (t + δ) (by linarith)
    have hnum : 0 ≤ 0.96 * Real.log (t + δ) := by nlinarith
    calc |S (t + δ)| ≤ 0.96 * Real.log (t + δ) / Real.log (Real.log (t + δ)) := h
      _ ≤ 0.96 * Real.log (t + δ) / ℓ := div_le_div_of_nonneg_left hnum hℓ0 hℓℓ
      _ ≤ 0.96 * (y + 1) / ℓ := by gcongr
  -- the numerical inequality
  have hnum := gap_numeric hL hB0 hBu hℓ hyT
  have hδπ : δ / π = 0.97 / B := by rw [hδdef]; field_simp; norm_num
  have hpos : 0 < N (t + δ) - N t := by
    rw [hN, hN]
    have hS2 : -(|S t| + |S (t + δ)|) ≤ S (t + δ) - S t := by
      have := neg_abs_le (S (t + δ)); have := le_abs_self (S t); linarith
    have hsum : |S t| + |S (t + δ)| ≤ 1.92 * (y + 1) / ℓ := by
      have : 0.96 * y / ℓ ≤ 0.96 * (y + 1) / ℓ := by gcongr; linarith
      have h2 : 0.96 * (y + 1) / ℓ + 0.96 * (y + 1) / ℓ = 1.92 * (y + 1) / ℓ := by ring
      linarith
    have hmainθ : 1.92 * (y + 1) / ℓ < (θ (t + δ) - θ t) / π := by
      rw [div_lt_iff₀ hℓ0]
      have hc' : δ / π * (y / 2 - 2) ≤ (θ (t + δ) - θ t) / π := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi]
        have : δ * (y / 2 - 2) ≤ δ * c := mul_le_mul_of_nonneg_left hc hδ0.le
        linarith
      rw [hδπ] at hc'
      nlinarith
    have : θ (t + δ) / π + 1 + S (t + δ) - (θ t / π + 1 + S t)
        = (θ (t + δ) - θ t) / π + (S (t + δ) - S t) := by ring
    rw [this]; linarith
  exact hcount t (t + δ) (by linarith)

/-! ### The explicit form -/

/-- `6.8·10⁻⁴ L e^{-248 L T₁} ≥ exp(-exp(exp(93L+7)))` for `L ≥ 0.05`. -/
theorem explicit_form {L : ℝ} (hL : 0.05 ≤ L) :
    Real.exp (-Real.exp (Real.exp (93 * L + 7))) ≤ 6.8e-4 * L * Real.exp (-(248 * L * T1 L)) := by
  have hL0 : 0 ≤ L := by linarith
  set y := Real.exp (93 * L + 6) with hydef
  set T := T1 L with hTdef
  have hy := y_ge hL0
  have hy400 : 400 ≤ y := by nlinarith
  have hT400 : 400 ≤ T := T1_one hL0
  have hTy : T = Real.exp y := rfl
  -- `exp(93L+7) = e y` and `exp(e y) = T · exp((e-1) y)`
  have h7 : Real.exp (93 * L + 7) = Real.exp 1 * y := by
    rw [hydef, ← Real.exp_add]; ring_nf
  have he : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hsplit : Real.exp (Real.exp 1 * y) = T * Real.exp ((Real.exp 1 - 1) * y) := by
    have key : ∀ z : ℝ, Real.exp (Real.exp 1 * z) = Real.exp z * Real.exp ((Real.exp 1 - 1) * z) :=
      fun z => by rw [← Real.exp_add]; congr 1; ring
    rw [hTy]; exact key y
  have hgrow : 4 * y ≤ Real.exp ((Real.exp 1 - 1) * y) := by
    have hk : 1.7 * y ≤ (Real.exp 1 - 1) * y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hk0 : (0 : ℝ) ≤ 1.7 * y := by linarith
    have h := Real.pow_div_factorial_le_exp _ (le_trans hk0 hk) 2
    have hf : ((Real.exp 1 - 1) * y) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ)
        = ((Real.exp 1 - 1) * y) ^ 2 / 2 := by norm_num [Nat.factorial]
    rw [hf] at h
    have hsq : (1.7 * y) ^ 2 ≤ ((Real.exp 1 - 1) * y) ^ 2 := pow_le_pow_left₀ hk0 hk 2
    have hy4 : 4 * y ≤ (1.7 * y) ^ 2 / 2 := by nlinarith
    linarith
  -- `log (1/(6.8e-4 L)) ≤ 11 ≤ y T`
  have hlogc : Real.log (6.8e-4 * L) ≥ -11 := by
    have h1 : Real.log (6.8e-4 * 0.05) ≤ Real.log (6.8e-4 * L) :=
      Real.log_le_log (by norm_num) (by nlinarith)
    have h2 : -11 ≤ Real.log (6.8e-4 * 0.05) := by
      have h11 : (59000 : ℝ) ≤ Real.exp 11 := by
        have he : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        have h : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
        have : (2.718 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) he.le 11
        rw [h]; nlinarith
      rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith
    linarith
  have hLy : 248 * L ≤ 3 * y := by
    have := Real.add_one_le_exp (93 * L + 6); nlinarith
  have hbound : 248 * L * T + 11 ≤ Real.exp (Real.exp (93 * L + 7)) := by
    rw [h7, hsplit]
    have : 248 * L * T ≤ 3 * y * T := mul_le_mul_of_nonneg_right hLy (by linarith)
    have h4 : T * (4 * y) ≤ T * Real.exp ((Real.exp 1 - 1) * y) :=
      mul_le_mul_of_nonneg_left hgrow (by linarith)
    nlinarith
  have hpos : 0 < 6.8e-4 * L := by nlinarith
  rw [show 6.8e-4 * L * Real.exp (-(248 * L * T)) = Real.exp (Real.log (6.8e-4 * L) - 248 * L * T) by
    rw [Real.exp_sub, Real.exp_log hpos, Real.exp_neg]; ring]
  apply Real.exp_le_exp.mpr
  linarith

/-- Corollary `cor:everywindow`: if `λ(L)` is at least the bound of Proposition `prop:everywindow`
with `κ = 30`, `ε = 0.03`, `T = T₁(L)`, `δ = π(1-ε)/B` and `B ≥ 23.47 L`, then
`λ(L) ≥ 6.8·10⁻⁴ L e^{-248 L T₁} ≥ exp(-exp(exp(93L+7)))` for `L ≥ 0.05`. -/
theorem corollary_large {L B lam : ℝ} (hL : 0.05 ≤ L) (hB : 23.47 * L ≤ B)
    (hprop : π * 0.03 ^ 2 * Real.exp (-8 * L * (1 + 30) * T1 L) / (32 * (π * (1 - 0.03) / B)) ≤ lam) :
    6.8e-4 * L * Real.exp (-(248 * L * T1 L)) ≤ lam
      ∧ Real.exp (-Real.exp (Real.exp (93 * L + 7))) ≤ lam := by
  have hL0 : 0 < L := by linarith
  have hpre := prefactor hL0 hB
  have hE : Real.exp (-8 * L * (1 + 30) * T1 L) = Real.exp (-(248 * L * T1 L)) := by ring_nf
  have hEpos : 0 < Real.exp (-(248 * L * T1 L)) := Real.exp_pos _
  have h1 : 6.8e-4 * L * Real.exp (-(248 * L * T1 L)) ≤ lam := by
    have hB0 : 0 < B := by nlinarith
    have hre : π * 0.03 ^ 2 * Real.exp (-8 * L * (1 + 30) * T1 L) / (32 * (π * (1 - 0.03) / B))
        = π * 0.03 ^ 2 / (32 * (π * (1 - 0.03) / B)) * Real.exp (-(248 * L * T1 L)) := by
      rw [hE]; ring
    rw [hre] at hprop
    nlinarith [mul_le_mul_of_nonneg_right hpre hEpos.le]
  exact ⟨h1, le_trans (explicit_form hL) h1⟩

/-- The case `L < 0.05`: `λ` is non-increasing in `L` (the test spaces increase), so the bound at
`0.05` covers smaller windows. -/
theorem corollary_small {lam : ℝ → ℝ} (hmono : ∀ L L', L ≤ L' → lam L' ≤ lam L)
    (h05 : Real.exp (-Real.exp (Real.exp (93 * 0.05 + 7))) ≤ lam 0.05) {L : ℝ} (hL : L < 0.05) :
    Real.exp (-Real.exp (Real.exp (93 * max L 0.05 + 7))) ≤ lam L := by
  rw [max_eq_right hL.le]
  exact le_trans h05 (hmono L 0.05 hL.le)

end WeilBounds
