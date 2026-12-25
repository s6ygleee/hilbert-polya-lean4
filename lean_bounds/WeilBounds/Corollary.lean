/-
Corollary `cor:everywindow` (explicit form), with `κ = 30`, `ε = 0.03`, `ε_K = 10⁻³`,
`log log T₁ = 12.2 L + 6` and `α = c/2 + log T₁`, `c = L(1+κ)T₁ = 31 L T₁`.

Proved here: that this `α` satisfies `(eq:alphachoice)`, the bounds `3.066 L ≤ B ≤ 3.069 L`, the gap
condition (every interval `(t, t+δ]` with `t ≥ T₁` contains an ordinate) from the Riemann-von
Mangoldt formula, the lower bound for `θ'` and the bound for `S` under RH, which enter as
hypotheses, the prefactor `π ε²/(4δ) ≥ 7.1·10⁻⁴ L`, and the final form, including `L < 0.05` by
monotonicity of `λ`.
-/
import Mathlib
import WeilBounds.EveryWindow

namespace WeilBounds

open Real

/-- `T₁ = exp(exp(12.2L+6))`. -/
noncomputable def T1 (L : ℝ) : ℝ := Real.exp (Real.exp (12.2 * L + 6))

/-- `c = L (1+κ) T₁` with `κ = 30`. -/
noncomputable def cW (L : ℝ) : ℝ := 31 * L * T1 L

/-- `E = 1/(1 + e^{1/2} √(8c+2) e^{2c})`, the bound of Lemma `lem:outside` at `a = (1+κ)T₁`. -/
noncomputable def EW (L : ℝ) : ℝ :=
  1 / (1 + Real.exp (1 / 2) * Real.sqrt (8 * cW L + 2) * Real.exp (2 * cW L))

/-- The Kaiser-Bessel parameter `α = c/2 + log T₁`. -/
noncomputable def αW (L : ℝ) : ℝ := cW L / 2 + Real.exp (12.2 * L + 6)

/-- `B = L + 4α(1+ε_K)/(κT₁)`. -/
noncomputable def BW (L : ℝ) : ℝ := L + 4 * αW L * 1.001 / (30 * T1 L)

theorem exp_six_ge : (400 : ℝ) ≤ Real.exp 6 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : (2.718 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
  rw [h6]; nlinarith

/-- `exp(12.2L+6) ≥ 400 (1 + 12.2 L)` for `L ≥ 0`. -/
theorem y_ge {L : ℝ} (hL : 0 ≤ L) : 400 * (1 + 12.2 * L) ≤ Real.exp (12.2 * L + 6) := by
  rw [Real.exp_add]
  have h1 : 1 + 12.2 * L ≤ Real.exp (12.2 * L) := by linarith [Real.add_one_le_exp (12.2 * L)]
  have h2 := exp_six_ge
  nlinarith [Real.exp_pos (12.2 * L)]

theorem T1_ge5 {L : ℝ} : Real.exp (12.2 * L + 6) ^ 5 / 120 ≤ T1 L := by
  have h := Real.pow_div_factorial_le_exp _ (Real.exp_pos (12.2 * L + 6)).le 5
  simpa [T1, Nat.factorial] using h

theorem T1_ge1 {L : ℝ} : Real.exp (12.2 * L + 6) ≤ T1 L := by
  have h := Real.add_one_le_exp (Real.exp (12.2 * L + 6))
  unfold T1; linarith

theorem T1_one {L : ℝ} (hL : 0 ≤ L) : 400 ≤ T1 L := by
  have hy := y_ge hL
  have := T1_ge1 (L := L)
  nlinarith

/-- `B ≥ 3.066 L` (only `α ≥ c/2` is used). -/
theorem B_lower {L : ℝ} (hL : 0 < L) : 3.066 * L ≤ BW L := by
  have hT := T1_one hL.le
  have hy : 0 < Real.exp (12.2 * L + 6) := Real.exp_pos _
  have hTpos : 0 < 30 * T1 L := by linarith
  have key : 2.066 * L ≤ 4 * αW L * 1.001 / (30 * T1 L) := by
    rw [le_div_iff₀ hTpos]
    unfold αW cW
    nlinarith [mul_pos hL (show 0 < T1 L by linarith)]
  unfold BW; linarith

/-- `B ≤ 3.069 L` for `L ≥ 0.05`. -/
theorem B_upper {L : ℝ} (hL : 0.05 ≤ L) : BW L ≤ 3.069 * L := by
  have hL0 : 0 ≤ L := by linarith
  set y := Real.exp (12.2 * L + 6) with hydef
  set T := T1 L with hTdef
  have hy := y_ge hL0
  have hy400 : 400 ≤ y := by nlinarith
  have hT5 : y ^ 5 / 120 ≤ T := T1_ge5
  have hTpos : 0 < T := by linarith [T1_one hL0]
  -- `4 · 1.001 · y ≤ 0.0002 L · 30 T`
  have hsmall : 4 * y * 1.001 ≤ 0.0002 * L * (30 * T) := by
    have hy2 : 160000 ≤ y ^ 2 := by nlinarith
    have hy4 : 160000 ^ 2 ≤ y ^ 4 := by nlinarith
    have hy5 : 160000 ^ 2 * y ≤ y ^ 5 := by nlinarith
    have hTy : 160000 ^ 2 * y / 120 ≤ T := by linarith
    have hLT : 0.05 * T ≤ L * T := mul_le_mul_of_nonneg_right hL hTpos.le
    nlinarith
  have hB : 4 * αW L * 1.001 / (30 * T) ≤ 2.069 * L := by
    rw [div_le_iff₀ (by linarith)]
    unfold αW cW
    rw [← hydef, ← hTdef]
    have hLT : 0 ≤ L * T := mul_nonneg hL0 hTpos.le
    linarith
  unfold BW; rw [← hTdef]; linarith

/-- `E ≤ 1` and `E ≥ e^{-2c}/(1 + 1.65 (8c+2))`. -/
theorem EW_bounds {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ EW L ∧ EW L ≤ 1 ∧ Real.exp (-(2 * cW L)) / (1 + 1.65 * (8 * cW L + 2)) ≤ EW L := by
  have hc : 0 ≤ cW L := by unfold cW; have := T1_one hL; positivity
  set D := 1 + Real.exp (1 / 2) * Real.sqrt (8 * cW L + 2) * Real.exp (2 * cW L) with hD
  have hD0 : 0 ≤ Real.exp (1 / 2) * Real.sqrt (8 * cW L + 2) * Real.exp (2 * cW L) := by positivity
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hE : EW L = 1 / D := rfl
  refine ⟨by rw [hE]; positivity, by rw [hE, div_le_one (by linarith)]; exact hD1, ?_⟩
  have hsq : Real.sqrt (8 * cW L + 2) ≤ 8 * cW L + 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have he : Real.exp (1 / 2) ≤ 1.65 := by
    have h := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hx : 0 < Real.exp (2 * cW L) := Real.exp_pos _
  have hDle : D ≤ (1 + 1.65 * (8 * cW L + 2)) * Real.exp (2 * cW L) := by
    rw [hD]
    have h1 : Real.exp (1 / 2) * Real.sqrt (8 * cW L + 2) ≤ 1.65 * (8 * cW L + 2) :=
      mul_le_mul he hsq (Real.sqrt_nonneg _) (by norm_num)
    have h2 : 1 ≤ Real.exp (2 * cW L) := Real.one_le_exp (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 hx.le]
  rw [hE, div_le_div_iff₀ (by positivity) (by linarith), Real.exp_neg]
  rw [show (Real.exp (2 * cW L))⁻¹ * D = D / Real.exp (2 * cW L) by ring, div_le_iff₀ hx]
  linarith

/-- `e² ≤ 7.39`. -/
theorem exp_two_le : Real.exp 2 ≤ 7.39 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]; nlinarith [Real.exp_pos 1]

/-- `log((2+ε_K)/ε_K) ≤ 7.7` for `ε_K = 10⁻³`. -/
theorem log_ratio_le : Real.log ((2 + 0.001) / 0.001) ≤ 7.7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h77 : (2001 : ℝ) ≤ Real.exp 7.7 := by
    have e1 : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    have h7' : (2.718 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) e1.le 7
    have h07 : (1.945 : ℝ) ≤ Real.exp 0.7 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.7 by norm_num); norm_num at this; linarith
    have hs : Real.exp 7.7 = Real.exp 7 * Real.exp 0.7 := by rw [← Real.exp_add]; norm_num
    have h1095 : (1095 : ℝ) ≤ (2.718 : ℝ) ^ 7 := by norm_num
    rw [hs, h7]
    have hA : (1095 : ℝ) ≤ Real.exp 1 ^ 7 := le_trans h1095 h7'
    nlinarith
  norm_num; linarith

/-- `2y ≤ T` from `y ≥ 400` and `T ≥ y⁵/120`. -/
theorem two_y_le {y T : ℝ} (hy : 400 ≤ y) (hT5 : y ^ 5 / 120 ≤ T) : 2 * y ≤ T := by
  have hy0 : 0 ≤ y := by linarith
  have hy2 : 160000 ≤ y ^ 2 := by nlinarith [mul_le_mul hy hy (by norm_num) hy0]
  have hy4' : 160000 * 160000 ≤ y ^ 2 * y ^ 2 := mul_le_mul hy2 hy2 (by norm_num) (by positivity)
  have hy4 : 240 ≤ y ^ 4 := by nlinarith
  have h5 : y * 240 ≤ y * y ^ 4 := mul_le_mul_of_nonneg_left hy4 hy0
  have h5' : y * y ^ 4 = y ^ 5 := by ring
  linarith

/-- The size condition behind `(eq:alphachoice)`: `13100 · 322896 · L³ ≤ 0.0027 T` when
`y ≥ 400(1 + 12.2 L)` and `T ≥ y⁵/120`. -/
theorem alpha_key {L y T : ℝ} (hL : 0.05 ≤ L) (hy : 400 * (1 + 12.2 * L) ≤ y)
    (hT5 : y ^ 5 / 120 ≤ T) : 13100 * 322896 * L ^ 3 ≤ 0.0027 * T := by
  have hL3 : L ≤ y / 4880 := by linarith
  have hy400 : 400 ≤ y := by linarith
  have hL3' : L ^ 3 ≤ (y / 4880) ^ 3 := pow_le_pow_left₀ (by linarith) hL3 3
  have hy2 : (1618 : ℝ) ≤ y ^ 2 := by nlinarith [mul_le_mul hy400 hy400 (by norm_num) (by linarith)]
  have hy3 : 0 ≤ y ^ 3 := by positivity
  have h1 : 13100 * 322896 * L ^ 3 ≤ 13100 * 322896 * (y / 4880) ^ 3 :=
    mul_le_mul_of_nonneg_left hL3' (by norm_num)
  have e1 : 13100 * 322896 * (y / 4880) ^ 3 = (13100 * 322896 / 4880 ^ 3) * y ^ 3 := by ring
  have e2 : 0.0027 * (y ^ 5 / 120) = 0.0027 / 120 * y ^ 3 * y ^ 2 := by ring
  have hc : (13100 * 322896 / 4880 ^ 3 : ℝ) ≤ 0.0027 / 120 * 1618 := by norm_num
  have h2 : 13100 * 322896 * (y / 4880) ^ 3 ≤ 0.0027 * (y ^ 5 / 120) := by
    rw [e1, e2]
    calc (13100 * 322896 / 4880 ^ 3 : ℝ) * y ^ 3 ≤ 0.0027 / 120 * 1618 * y ^ 3 :=
          mul_le_mul_of_nonneg_right hc hy3
      _ = 0.0027 / 120 * y ^ 3 * 1618 := by ring
      _ ≤ 0.0027 / 120 * y ^ 3 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
  have h3 : 0.0027 * (y ^ 5 / 120) ≤ 0.0027 * T := mul_le_mul_of_nonneg_left hT5 (by norm_num)
  exact h1.trans (h2.trans h3)

/-- The polynomial form: `2.0101² · 7.39² · 7.7² · c · 14c · 24LT ≤ π · 0.03² · T⁴` for `c = 31LT`. -/
theorem alpha_main {L T c : ℝ} (hL : 0 < L) (hT : 0 < T) (hc : c = 31 * L * T)
    (hkey : 13100 * 322896 * L ^ 3 ≤ 0.0027 * T) :
    2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * (14 * c * (24 * L * T)) ≤ π * 0.03 ^ 2 * T ^ 4 := by
  have hT3 : 0 ≤ T ^ 3 := by positivity
  have hA : 2.0101 ^ 2 * 7.39 ^ 2 * 7.7 ^ 2 ≤ (13100 : ℝ) := by norm_num
  have e1 : 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * (14 * c * (24 * L * T))
      = (2.0101 ^ 2 * 7.39 ^ 2 * 7.7 ^ 2) * (322896 * L ^ 3) * T ^ 3 := by rw [hc]; ring
  have e2 : (2.0101 ^ 2 * 7.39 ^ 2 * 7.7 ^ 2) * (322896 * L ^ 3) * T ^ 3
      ≤ 13100 * (322896 * L ^ 3) * T ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ hT3
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have e3 : 13100 * (322896 * L ^ 3) * T ^ 3 ≤ 0.0027 * T * T ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ hT3
    linarith
  have hpi : (0.0027 : ℝ) ≤ π * 0.03 ^ 2 := by nlinarith [Real.pi_gt_three]
  have e4 : 0.0027 * T * T ^ 3 ≤ π * 0.03 ^ 2 * T ^ 4 := by
    have h : 0.0027 * T * T ^ 3 = 0.0027 * T ^ 4 := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right hpi (by positivity)
  rw [e1]
  exact e2.trans (e3.trans e4)

/-- The comparison of the two sides of `(eq:alphachoice)` after squaring, with `X = e^{-2c}`. -/
theorem alpha_final {L T c X : ℝ} (hL : 0 < L) (hT : 0 < T) (hc0 : 0 < c) (hX : 0 ≤ X)
    (hmain : 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * (14 * c * (24 * L * T)) ≤ π * 0.03 ^ 2 * T ^ 4) :
    2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * X * (T ^ 2)⁻¹ ^ 2
      ≤ π * 0.03 ^ 2 * (X / (14 * c)) / (24 * L * T) := by
  have hT4 : 0 < T ^ 4 := by positivity
  have hD : 0 < 14 * c * (24 * L * T) := by positivity
  have hL1 : 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * X * (T ^ 2)⁻¹ ^ 2
      = 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * X / T ^ 4 := by ring
  have hR1 : π * 0.03 ^ 2 * (X / (14 * c)) / (24 * L * T)
      = π * 0.03 ^ 2 * X / (14 * c * (24 * L * T)) := by ring
  rw [hL1, hR1, div_le_div_iff₀ hT4 hD]
  calc 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * X * (14 * c * (24 * L * T))
      = X * (2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * (14 * c * (24 * L * T))) := by ring
    _ ≤ X * (π * 0.03 ^ 2 * T ^ 4) := mul_le_mul_of_nonneg_left hmain hX
    _ = π * 0.03 ^ 2 * X * T ^ 4 := by ring

/-- The first two steps of the squared comparison: replacing `e²`, `α` and the logarithm by their
bounds. -/
theorem alpha_square_le {a c lg e2 Z : ℝ} (ha0 : 0 ≤ a) (hac : a ≤ c) (hlg0 : 0 ≤ lg)
    (hlg : lg ≤ 7.7) (he0 : 0 ≤ e2) (he : e2 ≤ 7.39) (hZ : 0 ≤ Z) :
    2.0101 ^ 2 * e2 ^ 2 * a * lg ^ 2 * Z ≤ 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * Z := by
  have hc0 : 0 ≤ c := le_trans ha0 hac
  have h1 : e2 ^ 2 ≤ 7.39 ^ 2 := pow_le_pow_left₀ he0 he 2
  have h2 : lg ^ 2 ≤ 7.7 ^ 2 := pow_le_pow_left₀ hlg0 hlg 2
  have h3 : e2 ^ 2 * a ≤ 7.39 ^ 2 * c := mul_le_mul h1 hac ha0 (by norm_num)
  have h4 : e2 ^ 2 * a * lg ^ 2 ≤ 7.39 ^ 2 * c * 7.7 ^ 2 :=
    mul_le_mul h3 h2 (sq_nonneg _) (mul_nonneg (by norm_num) hc0)
  have h5 := mul_le_mul_of_nonneg_right h4 hZ
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2.0101 ^ 2 by norm_num)
  calc 2.0101 ^ 2 * e2 ^ 2 * a * lg ^ 2 * Z = 2.0101 ^ 2 * (e2 ^ 2 * a * lg ^ 2 * Z) := by ring
    _ ≤ 2.0101 ^ 2 * (7.39 ^ 2 * c * 7.7 ^ 2 * Z) := h6
    _ = 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * Z := by ring

/-- The choice `α = c/2 + log T₁` satisfies `(eq:alphachoice)` with `ε = 0.03`, `ε_K = 10⁻³`. -/
theorem alpha_admissible {L : ℝ} (hL : 0.05 ≤ L) :
    2.0101 * Real.exp 2 * Real.sqrt (αW L) * Real.log ((2 + 0.001) / 0.001) * Real.exp (-2 * αW L)
      ≤ Real.sqrt (π * 0.03 ^ 2 * EW L / (24 * L * T1 L)) := by
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨-, -, hElow⟩ := EW_bounds hL0
  have hT400 : 400 ≤ T1 L := T1_one hL0
  set y := Real.exp (12.2 * L + 6) with hydef
  set T := T1 L with hTdef
  have hy : 400 * (1 + 12.2 * L) ≤ y := y_ge hL0
  have hy400 : 400 ≤ y := by nlinarith
  have hT5 : y ^ 5 / 120 ≤ T := T1_ge5
  have hTy : T = Real.exp y := rfl
  have hTpos : 0 < T := by linarith
  set c := cW L with hcdef
  have hc : c = 31 * L * T := rfl
  have hcT : 1.55 * T ≤ c := by
    rw [hc]; nlinarith [mul_le_mul_of_nonneg_right hL hTpos.le]
  have hc0 : 0 < c := by linarith
  have hα : αW L = c / 2 + y := rfl
  have hT2y : 2 * y ≤ T := two_y_le hy400 hT5
  have hαc : αW L ≤ c := by rw [hα]; linarith
  have hα0 : 0 < αW L := by rw [hα]; linarith
  have he2 : Real.exp 2 ≤ 7.39 := exp_two_le
  have hlog : Real.log ((2 + 0.001) / 0.001) ≤ 7.7 := log_ratio_le
  have hlog0 : 0 ≤ Real.log ((2 + 0.001) / 0.001) := Real.log_nonneg (by norm_num)
  -- `e^{-2α} = e^{-c} / T²`
  have hexp : Real.exp (-2 * αW L) = Real.exp (-c) * (T ^ 2)⁻¹ := by
    rw [hα, hTy, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
  -- the right side from below
  have hD : 1 + 1.65 * (8 * c + 2) ≤ 14 * c := by linarith
  have hRin : π * 0.03 ^ 2 * (Real.exp (-(2 * c)) / (14 * c)) / (24 * L * T)
      ≤ π * 0.03 ^ 2 * EW L / (24 * L * T) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc Real.exp (-(2 * c)) / (14 * c) ≤ Real.exp (-(2 * c)) / (1 + 1.65 * (8 * c + 2)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hD
      _ ≤ EW L := hElow
  -- compare squares
  apply Real.le_sqrt_of_sq_le
  have hsqα : Real.sqrt (αW L) ^ 2 = αW L := Real.sq_sqrt hα0.le
  have hec : Real.exp (-c) ^ 2 = Real.exp (-(2 * c)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hX : 0 < Real.exp (-(2 * c)) := Real.exp_pos _
  have hZ : 0 ≤ Real.exp (-(2 * c)) * (T ^ 2)⁻¹ ^ 2 := by positivity
  have hkey := alpha_key hL hy hT5
  have hmain := alpha_main hLpos hTpos hc hkey
  have hfin := alpha_final hLpos hTpos hc0 hX.le hmain
  have hsq := alpha_square_le hα0.le hαc hlog0 hlog (Real.exp_pos 2).le he2 hZ
  have e0 : (2.0101 * Real.exp 2 * Real.sqrt (αW L) * Real.log ((2 + 0.001) / 0.001)
        * Real.exp (-2 * αW L)) ^ 2
      = 2.0101 ^ 2 * Real.exp 2 ^ 2 * αW L * Real.log ((2 + 0.001) / 0.001) ^ 2
          * (Real.exp (-(2 * c)) * (T ^ 2)⁻¹ ^ 2) := by
    have hsq5 : ∀ e s lg E1 E2 : ℝ, (2.0101 * e * s * lg * (E1 * E2)) ^ 2
        = 2.0101 ^ 2 * e ^ 2 * s ^ 2 * lg ^ 2 * (E1 ^ 2 * E2 ^ 2) := fun _ _ _ _ _ => by ring
    rw [hexp, hsq5, hsqα, hec]
  have e5 : 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * (Real.exp (-(2 * c)) * (T ^ 2)⁻¹ ^ 2)
      = 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * Real.exp (-(2 * c)) * (T ^ 2)⁻¹ ^ 2 := by ring
  rw [e0]
  calc _ ≤ 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * (Real.exp (-(2 * c)) * (T ^ 2)⁻¹ ^ 2) := hsq
    _ = 2.0101 ^ 2 * 7.39 ^ 2 * c * 7.7 ^ 2 * Real.exp (-(2 * c)) * (T ^ 2)⁻¹ ^ 2 := e5
    _ ≤ π * 0.03 ^ 2 * (Real.exp (-(2 * c)) / (14 * c)) / (24 * L * T) := hfin
    _ ≤ π * 0.03 ^ 2 * EW L / (24 * L * T) := hRin

/-- `δ = π (1-ε)/B` with `ε = 0.03` lies in `(0, 63]` when `B ≥ 3.066 L` and `L ≥ 0.05`. -/
theorem delta_bounds {L B : ℝ} (hL : 0.05 ≤ L) (hB : 3.066 * L ≤ B) :
    0 < π * (1 - 0.03) / B ∧ π * (1 - 0.03) / B ≤ 63 := by
  have hB0 : 0 < B := by nlinarith
  refine ⟨by have := Real.pi_pos; positivity, ?_⟩
  rw [div_le_iff₀ hB0]
  nlinarith [Real.pi_lt_four]

/-- The prefactor: `π ε²/(4δ) ≥ 7.1·10⁻⁴ L` for `ε = 0.03`, `δ = π(1-ε)/B`, `B ≥ 3.066 L`. -/
theorem prefactor {L B : ℝ} (hL : 0 < L) (hB : 3.066 * L ≤ B) :
    7.1e-4 * L ≤ π * 0.03 ^ 2 / (4 * (π * (1 - 0.03) / B)) := by
  have hB0 : 0 < B := by nlinarith
  have hpi : 0 < π := Real.pi_pos
  have h : π * 0.03 ^ 2 / (4 * (π * (1 - 0.03) / B)) = 0.03 ^ 2 * B / (4 * (1 - 0.03)) := by
    field_simp
  rw [h, le_div_iff₀ (by norm_num)]
  nlinarith

/-! ### The gap condition -/

/-- The numerical heart of the gap condition: for `t ≥ T₁`, with `y = log t`, `ℓ = log log t`,
`(δ/π)(y/2 - 2) ℓ > 1.92 (y + 1)`, when `δ/π = 0.97/B`, `B ≤ 3.069 L`, `ℓ ≥ 12.2L+6` and
`y ≥ exp(12.2L+6)`. -/
theorem gap_numeric {L B y ℓ : ℝ} (hL : 0.05 ≤ L) (hB0 : 0 < B) (hB : B ≤ 3.069 * L)
    (hℓ : 12.2 * L + 6 ≤ ℓ) (hy : Real.exp (12.2 * L + 6) ≤ y) :
    1.92 * (y + 1) < 0.97 / B * (y / 2 - 2) * ℓ := by
  have hL0 : 0 ≤ L := by linarith
  have hy4 : 400 * (1 + 12.2 * L) ≤ y := le_trans (y_ge hL0) hy
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hB0]
  have hy2 : 0 ≤ y / 2 - 2 := by nlinarith
  have h1 : 0.97 * (y / 2 - 2) * (12.2 * L + 6) ≤ 0.97 * (y / 2 - 2) * ℓ := by
    apply mul_le_mul_of_nonneg_left hℓ; positivity
  have h2 : 1.92 * (y + 1) * B ≤ 1.92 * (y + 1) * (3.069 * L) := by
    apply mul_le_mul_of_nonneg_left hB; nlinarith
  nlinarith

/-- Every interval `(t, t+δ]` with `t ≥ T₁` contains an ordinate. The inputs are the
Riemann-von Mangoldt formula `N = θ/π + 1 + S`, the lower bound `θ'(u) ≥ ½ log(u/2π) - u⁻²` for
`u ≥ 10` (Stirling's series with remainder), the bound `|S(u)| ≤ 0.96 log u / log log u` for
`u ≥ 2π` under RH, and the fact that an increase of `N` on `(a, b]` means an ordinate there. -/
theorem gap_condition {L B : ℝ} (hL : 0.05 ≤ L) (hB : 3.066 * L ≤ B) (hBu : B ≤ 3.069 * L)
    (θ θ' S N : ℝ → ℝ) (Ord : Set ℝ)
    (hθd : ∀ u, 10 ≤ u → HasDerivAt θ (θ' u) u)
    (hθ' : ∀ u, 10 ≤ u → (1 / 2) * Real.log (u / (2 * π)) - u⁻¹ ^ 2 ≤ θ' u)
    (hS : ∀ u, 2 * π ≤ u → |S u| ≤ 0.96 * Real.log u / Real.log (Real.log u))
    (hN : ∀ u, N u = θ u / π + 1 + S u)
    (hcount : ∀ a b, N a < N b → ∃ γ ∈ Ord, a < γ ∧ γ ≤ b) :
    ∀ t, T1 L ≤ t → ∃ γ ∈ Ord, t < γ ∧ γ ≤ t + π * (1 - 0.03) / B := by
  intro t ht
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
  have hyT : Real.exp (12.2 * L + 6) ≤ y := by
    have : Real.log (T1 L) ≤ Real.log t := Real.log_le_log (by linarith) ht
    rwa [T1, Real.log_exp] at this
  have hy400 : 400 ≤ y := le_trans (by nlinarith [y_ge hL0]) hyT
  have hy0 : 0 < y := by linarith
  set ℓ := Real.log y with hℓdef
  have hℓ : 12.2 * L + 6 ≤ ℓ := by
    have := Real.log_le_log (Real.exp_pos _) hyT
    rwa [Real.log_exp] at this
  have hℓ0 : 0 < ℓ := by nlinarith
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

/-- `exp(-exp(exp(12.2L+7))) ≤ 7.1·10⁻⁴ L E` for `L ≥ 0.05`. -/
theorem explicit_form {L : ℝ} (hL : 0.05 ≤ L) :
    Real.exp (-Real.exp (Real.exp (12.2 * L + 7))) ≤ 7.1e-4 * L * EW L := by
  have hL0 : 0 ≤ L := by linarith
  set y := Real.exp (12.2 * L + 6) with hydef
  set T := T1 L with hTdef
  have hy := y_ge hL0
  have hy400 : 400 ≤ y := by nlinarith
  have hT400 : 400 ≤ T := T1_one hL0
  have hTy : T = Real.exp y := rfl
  have h7 : Real.exp (12.2 * L + 7) = Real.exp 1 * y := by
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
  -- `log(7.1e-4 L) ≥ -11`
  have hlogc : -11 ≤ Real.log (7.1e-4 * L) := by
    have h1 : Real.log (7.1e-4 * 0.05) ≤ Real.log (7.1e-4 * L) :=
      Real.log_le_log (by norm_num) (by nlinarith)
    have h2 : -11 ≤ Real.log (7.1e-4 * 0.05) := by
      have h11 : (59000 : ℝ) ≤ Real.exp 11 := by
        have he' : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        have h : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
        have : (2.718 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) he'.le 11
        rw [h]; nlinarith
      rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith
    linarith
  -- `E ≥ e^{-2c}/(1+1.65(8c+2)) ≥ exp(-(15.2 c + 4.3))`
  obtain ⟨hE0, -, hElow⟩ := EW_bounds hL0
  set c := cW L with hcdef
  have hc : c = 31 * L * T := rfl
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hEexp : Real.exp (-(15.2 * c + 4.3)) ≤ EW L := by
    have h1 : 1 + 1.65 * (8 * c + 2) ≤ Real.exp (13.2 * c + 4.3) := by
      have := Real.add_one_le_exp (13.2 * c + 4.3); nlinarith
    have hsplit2 : Real.exp (-(15.2 * c + 4.3)) = Real.exp (-(2 * c)) / Real.exp (13.2 * c + 4.3) := by
      rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]; congr 1; ring
    rw [hsplit2]
    calc Real.exp (-(2 * c)) / Real.exp (13.2 * c + 4.3)
        ≤ Real.exp (-(2 * c)) / (1 + 1.65 * (8 * c + 2)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h1
      _ ≤ EW L := hElow
  -- `15.2 c + 4.3 + 11 ≤ exp(exp(12.2L+7))`
  have hLy : 471.2 * L ≤ 0.1 * y := by nlinarith
  have hbound : 15.2 * c + 4.3 + 11 ≤ Real.exp (Real.exp (12.2 * L + 7)) := by
    rw [h7, hsplit, hc]
    have h1 : 15.2 * (31 * L * T) ≤ 0.1 * y * T := by nlinarith
    have h4 : T * (4 * y) ≤ T * Real.exp ((Real.exp 1 - 1) * y) :=
      mul_le_mul_of_nonneg_left hgrow (by linarith)
    nlinarith
  have hpos : 0 < 7.1e-4 * L := by nlinarith
  have hstep : Real.exp (-Real.exp (Real.exp (12.2 * L + 7)))
      ≤ Real.exp (Real.log (7.1e-4 * L)) * Real.exp (-(15.2 * c + 4.3)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  rw [Real.exp_log hpos] at hstep
  calc Real.exp (-Real.exp (Real.exp (12.2 * L + 7))) ≤ 7.1e-4 * L * Real.exp (-(15.2 * c + 4.3)) := hstep
    _ ≤ 7.1e-4 * L * EW L := mul_le_mul_of_nonneg_left hEexp hpos.le

/-- Corollary `cor:everywindow`: if `λ(L)` is at least the bound of Proposition `prop:everywindow`
with `ε = 0.03`, `E = EW L`, `δ = π(1-ε)/B` and `B ≥ 3.066 L`, then
`λ(L) ≥ 7.1·10⁻⁴ L E ≥ exp(-exp(exp(12.2L+7)))` for `L ≥ 0.05`. -/
theorem corollary_large {L B lam : ℝ} (hL : 0.05 ≤ L) (hB : 3.066 * L ≤ B)
    (hprop : π * 0.03 ^ 2 * EW L / (4 * (π * (1 - 0.03) / B)) ≤ lam) :
    7.1e-4 * L * EW L ≤ lam ∧ Real.exp (-Real.exp (Real.exp (12.2 * L + 7))) ≤ lam := by
  have hL0 : 0 < L := by linarith
  have hpre := prefactor hL0 hB
  obtain ⟨hE0, -, -⟩ := EW_bounds hL0.le
  have h1 : 7.1e-4 * L * EW L ≤ lam := by
    have hB0 : 0 < B := by nlinarith
    have hre : π * 0.03 ^ 2 * EW L / (4 * (π * (1 - 0.03) / B))
        = π * 0.03 ^ 2 / (4 * (π * (1 - 0.03) / B)) * EW L := by ring
    rw [hre] at hprop
    nlinarith [mul_le_mul_of_nonneg_right hpre hE0]
  exact ⟨h1, le_trans (explicit_form hL) h1⟩

/-- The case `L < 0.05`: `λ` is non-increasing in `L` (the test spaces increase), so the bound at
`0.05` covers smaller windows. -/
theorem corollary_small {lam : ℝ → ℝ} (hmono : ∀ L L', L ≤ L' → lam L' ≤ lam L)
    (h05 : Real.exp (-Real.exp (Real.exp (12.2 * 0.05 + 7))) ≤ lam 0.05) {L : ℝ} (hL : L < 0.05) :
    Real.exp (-Real.exp (Real.exp (12.2 * max L 0.05 + 7))) ≤ lam L := by
  rw [max_eq_right hL.le]
  exact le_trans h05 (hmono L 0.05 hL.le)

end WeilBounds
