/-
Proposition `prop:everywindow` (effective lower bound on every window, under RH).

The analytic inputs, for one test function normalized by `‖φ‖ = 1`, are hypotheses collected in
`EveryWindowInputs`: Lemma `lem:sampling` applied to `g = φ h` (in the form proved in
`Sampling.lean`), Lemma `lem:outside` with `a = (1+κ) T₁` (proved in `OutsideEnergy.lean`), the bounds
of the cutoff `h` through the tail of `ψ_m`, the bound `|φ| ≤ (L/π)^{1/2}`, and the explicit formula
under RH. The choice of `m`, the tail arithmetic of the cutoff, the grid count and the assembly are
proved here.
-/
import Mathlib

namespace WeilBounds

open Real

/-! ### The cutoff -/

/-- `(m-1) I_m ≥ 1` for `m ≥ 3`, from `I_m ≥ 0.84 (3π/m)^{1/2}`. -/
theorem cutoff_mass {m Im : ℝ} (hm : 3 ≤ m) (hI : 0.84 * Real.sqrt (3 * π / m) ≤ Im) :
    1 ≤ (m - 1) * Im := by
  have hm0 : 0 < m := by linarith
  have hpi : 3 < π := Real.pi_gt_three
  -- ((m-1) √(3π/m))² = (m-1)² 3π/m ≥ 4π ≥ 12
  have hq : (4 : ℝ) / 3 ≤ (m - 1) ^ 2 / m := by
    rw [le_div_iff₀ hm0]; nlinarith
  have hsq : Real.sqrt (3 * π / m) ^ 2 = 3 * π / m := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (3 * π / m) := Real.sqrt_nonneg _
  have hbig : 12 ≤ ((m - 1) * Real.sqrt (3 * π / m)) ^ 2 := by
    have : ((m - 1) * Real.sqrt (3 * π / m)) ^ 2 = 3 * π * ((m - 1) ^ 2 / m) := by
      rw [mul_pow, hsq]; field_simp
    rw [this]; nlinarith
  have hX : 2 ≤ (m - 1) * Real.sqrt (3 * π / m) := by
    have h0 : 0 ≤ (m - 1) * Real.sqrt (3 * π / m) := mul_nonneg (by linarith) hs0
    nlinarith
  have : (m - 1) * (0.84 * Real.sqrt (3 * π / m)) ≤ (m - 1) * Im :=
    mul_le_mul_of_nonneg_left hI (by linarith)
  nlinarith

/-- The tail of `ψ_m` beyond `s` with `a s = e`: from `tail ≤ 2/((m-1) I_m) (a s)^{1-m}` and
`(m-1) I_m ≥ 1` we get `tail ≤ η = 2 e e^{-m}`. -/
theorem cutoff_tail {m Im tail : ℝ} (hmass : 1 ≤ (m - 1) * Im)
    (htail : tail ≤ 2 / ((m - 1) * Im) * Real.exp (1 - m)) :
    tail ≤ 2 * Real.exp 1 * Real.exp (-m) := by
  have hpos : 0 < (m - 1) * Im := by linarith
  have h1 : 2 / ((m - 1) * Im) ≤ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have he : Real.exp (1 - m) = Real.exp 1 * Real.exp (-m) := by
    rw [← Real.exp_add]; ring_nf
  calc tail ≤ 2 / ((m - 1) * Im) * Real.exp (1 - m) := htail
    _ ≤ 2 * Real.exp (1 - m) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * Real.exp 1 * Real.exp (-m) := by rw [he]; ring

/-- `η = 2 e e^{-m} ≤ 1/2` once `m ≥ 4`. -/
theorem eta_le_half {m : ℝ} (hm : 4 ≤ m) : 2 * Real.exp 1 * Real.exp (-m) ≤ 1 / 2 := by
  have h1 : 2 * Real.exp 1 * Real.exp (-m) ≤ 2 * Real.exp 1 * Real.exp (-4) := by
    have := Real.exp_le_exp.mpr (show -m ≤ -4 by linarith)
    nlinarith [Real.exp_pos 1]
  have h2 : Real.exp 1 * Real.exp (-4) = Real.exp (-3) := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (-3) ≤ 1 / 4 := by
    have h : (4 : ℝ) ≤ Real.exp 3 := by
      have := Real.add_one_le_exp (3 : ℝ); linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  nlinarith

/-! ### The choice of `m` -/

/-- The right side of `(eq:mchoice)`. -/
noncomputable def mRHS (L κ T δ ε : ℝ) : ℝ :=
  4 * L * (1 + κ) * T + (1 / 2) * Real.log (2 * T + δ) + (1 / 2) * Real.log (1 + L)
    + Real.log (1 / ε) + 4

/-- The choice of `m` makes the grid part small:
`4 e² e^{-2m} (2T+δ) L/π ≤ (ε²/64) e^{-8L(1+κ)T}` (this uses `log(256 e²/π) < 8`). -/
theorem grid_bound {L κ T δ ε m : ℝ} (hL : 0 < L) (hT : 0 < T) (hδ : 0 < δ) (hε : 0 < ε)
    (hm : mRHS L κ T δ ε ≤ m) :
    4 * Real.exp 1 ^ 2 * Real.exp (-2 * m) * (2 * T + δ) * L / π
      ≤ ε ^ 2 / 64 * Real.exp (-8 * L * (1 + κ) * T) := by
  unfold mRHS at hm
  set A := Real.exp (-8 * L * (1 + κ) * T) with hA
  have hW : 0 < 2 * T + δ := by linarith
  have hL1 : 0 < 1 + L := by linarith
  have hlogε : Real.log (1 / ε) = - Real.log ε := by rw [one_div, Real.log_inv]
  have key : Real.exp (-2 * m) * ((2 * T + δ) * (1 + L)) ≤ ε ^ 2 * Real.exp (-8) * A := by
    have lhs : Real.exp (-2 * m) * ((2 * T + δ) * (1 + L))
        = Real.exp (-2 * m + Real.log (2 * T + δ) + Real.log (1 + L)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hW, Real.exp_log hL1]; ring
    have rhs : ε ^ 2 * Real.exp (-8) * A
        = Real.exp (2 * Real.log ε + (-8) + (-8 * L * (1 + κ) * T)) := by
      rw [Real.exp_add, Real.exp_add, hA]
      have : Real.exp (2 * Real.log ε) = ε ^ 2 := by
        rw [show 2 * Real.log ε = Real.log ε + Real.log ε by ring, Real.exp_add, Real.exp_log hε]
        ring
      rw [this]
    rw [lhs, rhs]
    apply Real.exp_le_exp.mpr
    rw [hlogε] at hm
    nlinarith
  have he1 : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hbig : (256 : ℝ) ≤ π * Real.exp 6 := by
    have h27 : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt he1) 6
    have : (300 : ℝ) ≤ Real.exp 6 := by rw [he6]; nlinarith [h27]
    nlinarith [Real.pi_gt_three]
  have hconst : Real.exp 1 ^ 2 * Real.exp (-8) * Real.exp 6 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hApos : 0 < A := Real.exp_pos _
  have hpi : 0 < π := Real.pi_pos
  have hem : 0 < Real.exp (-2 * m) := Real.exp_pos _
  rw [div_le_iff₀ hpi]
  have step1 : Real.exp (-2 * m) * (2 * T + δ) * L ≤ ε ^ 2 * Real.exp (-8) * A := by
    have : Real.exp (-2 * m) * (2 * T + δ) * L ≤ Real.exp (-2 * m) * ((2 * T + δ) * (1 + L)) := by
      have : (2 * T + δ) * L ≤ (2 * T + δ) * (1 + L) := by nlinarith
      nlinarith
    linarith
  have step2 : 4 * Real.exp 1 ^ 2 * (ε ^ 2 * Real.exp (-8) * A) ≤ ε ^ 2 / 64 * A * π := by
    have h6 : 0 < Real.exp 6 := Real.exp_pos _
    have : 4 * Real.exp 1 ^ 2 * Real.exp (-8) * 64 ≤ π := by
      have hk : Real.exp 1 ^ 2 * Real.exp (-8) = 1 / Real.exp 6 := by
        field_simp; linarith [hconst]
      rw [show 4 * Real.exp 1 ^ 2 * Real.exp (-8) * 64
          = 256 * (Real.exp 1 ^ 2 * Real.exp (-8)) by ring, hk]
      rw [mul_one_div, div_le_iff₀ h6]; linarith
    have hεA : 0 ≤ ε ^ 2 * A := by positivity
    nlinarith
  calc 4 * Real.exp 1 ^ 2 * Real.exp (-2 * m) * (2 * T + δ) * L
      = 4 * Real.exp 1 ^ 2 * (Real.exp (-2 * m) * (2 * T + δ) * L) := by ring
    _ ≤ 4 * Real.exp 1 ^ 2 * (ε ^ 2 * Real.exp (-8) * A) :=
        mul_le_mul_of_nonneg_left step1 (by positivity)
    _ ≤ ε ^ 2 / 64 * A * π := step2

/-- `m ≥ 4` follows from `(eq:mchoice)` when `T ≥ 1`, `κ, L, δ > 0` and `0 < ε < 1`. -/
theorem m_ge_four {L κ T δ ε m : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hT : 1 ≤ T) (hδ : 0 < δ)
    (hε : 0 < ε) (hε1 : ε < 1) (hm : mRHS L κ T δ ε ≤ m) : 4 ≤ m := by
  unfold mRHS at hm
  have h1 : 0 ≤ Real.log (2 * T + δ) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h4 : 0 ≤ 4 * L * (1 + κ) * T := by positivity
  linarith

/-! ### The grid part -/

/-- A grid on `[-T, T]` of spacing at most `δ` containing `±T` has at most `2T/δ + 1` points; with
weights at most `δ` and `|g|² ≤ η² L/π` there, its part of the sampling sum is at most
`η² (2T+δ) L/π`. -/
theorem grid_part {Grid n T δ η L : ℝ} (hδ : 0 < δ) (hn : n ≤ 2 * T / δ + 1) (hn0 : 0 ≤ n)
    (hGrid : Grid ≤ n * (δ * (η ^ 2 * L / π))) (hL : 0 ≤ L) :
    Grid ≤ η ^ 2 * (2 * T + δ) * L / π := by
  have hw : 0 ≤ δ * (η ^ 2 * L / π) := by have := Real.pi_pos; positivity
  calc Grid ≤ n * (δ * (η ^ 2 * L / π)) := hGrid
    _ ≤ (2 * T / δ + 1) * (δ * (η ^ 2 * L / π)) := mul_le_mul_of_nonneg_right hn hw
    _ = η ^ 2 * (2 * T + δ) * L / π := by field_simp

/-! ### Assembly -/

/-- Named analytic inputs of `prop:everywindow` for one test function, normalized by `‖φ‖ = 1`.
`ratio` is the Rayleigh quotient `q_L[f]/‖f‖²` of that test function. -/
structure EveryWindowInputs (L κ T δ ε m : ℝ) where
  /-- `‖g‖²`, the outside energy beyond `(1+κ)T`, the grid and ordinate parts, `Σ |φ(γ)|²`,
  the height of the cutoff on the hole and the Rayleigh quotient. -/
  G : ℝ
  Out : ℝ
  Grid : ℝ
  Ord : ℝ
  sumPhi : ℝ
  η : ℝ
  ratio : ℝ
  /-- Lemma `lem:sampling` (with `B δ = π(1-ε)`). -/
  sampling : ε ^ 2 * G ≤ Grid + Ord
  /-- `h ≥ 1 - η` beyond `(1+κ)T`. -/
  g_ge : (1 - η) ^ 2 * Out ≤ G
  /-- Lemma `lem:outside` with `a = (1+κ)T`. -/
  outside : Real.exp (-8 * L * ((1 + κ) * T)) / 8 ≤ Out
  eta_nonneg : 0 ≤ η
  /-- `η` is the tail bound of `ψ_m` (Lemma `cutoff_tail`). -/
  eta_le : η ≤ 2 * Real.exp 1 * Real.exp (-m)
  /-- Lemma `grid_part`. -/
  grid_le : Grid ≤ η ^ 2 * (2 * T + δ) * L / π
  /-- `|g| ≤ |φ|` and weights at most `δ`. -/
  ord_le : Ord ≤ δ * sumPhi
  /-- The explicit formula under RH with `m_γ ≥ 1` and `‖φ‖² = 2π ‖f‖²`. -/
  explicit_formula : 2 * π * sumPhi ≤ ratio

/-- Proposition `prop:everywindow` for one test function:
`q_L[f]/‖f‖² ≥ π ε² e^{-8L(1+κ)T} / (32 δ)`. -/
theorem everywindow_ratio {L κ T δ ε m : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hT : 1 ≤ T) (hδ : 0 < δ)
    (hε : 0 < ε) (hε1 : ε < 1) (hm : mRHS L κ T δ ε ≤ m)
    (I : EveryWindowInputs L κ T δ ε m) :
    π * ε ^ 2 * Real.exp (-8 * L * (1 + κ) * T) / (32 * δ) ≤ I.ratio := by
  have hT0 : 0 < T := by linarith
  set E := Real.exp (-8 * L * (1 + κ) * T) with hE
  have hE' : Real.exp (-8 * L * ((1 + κ) * T)) = E := by rw [hE]; ring_nf
  have hEpos : 0 < E := Real.exp_pos _
  have hm4 := m_ge_four hL hκ hT hδ hε hε1 hm
  have heta_half : I.η ≤ 1 / 2 := le_trans I.eta_le (eta_le_half hm4)
  have hG : E / 32 ≤ I.G := by
    have h1 : (1 : ℝ) / 4 ≤ (1 - I.η) ^ 2 := by nlinarith [I.eta_nonneg]
    have hOut : E / 8 ≤ I.Out := by rw [← hE']; exact I.outside
    nlinarith [I.g_ge, mul_le_mul h1 hOut (by positivity) (by positivity)]
  have hgrid : I.Grid ≤ ε ^ 2 * E / 64 := by
    have hη2 : I.η ^ 2 ≤ 4 * Real.exp 1 ^ 2 * Real.exp (-2 * m) := by
      have h := mul_self_le_mul_self I.eta_nonneg I.eta_le
      have : Real.exp (-2 * m) = Real.exp (-m) * Real.exp (-m) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [h, this]
    have hb := grid_bound hL hT0 hδ hε hm
    have hW : 0 ≤ (2 * T + δ) * L / π := by have := Real.pi_pos; positivity
    calc I.Grid ≤ I.η ^ 2 * (2 * T + δ) * L / π := I.grid_le
      _ = I.η ^ 2 * ((2 * T + δ) * L / π) := by ring
      _ ≤ 4 * Real.exp 1 ^ 2 * Real.exp (-2 * m) * ((2 * T + δ) * L / π) :=
          mul_le_mul_of_nonneg_right hη2 hW
      _ = 4 * Real.exp 1 ^ 2 * Real.exp (-2 * m) * (2 * T + δ) * L / π := by ring
      _ ≤ ε ^ 2 / 64 * E := hb
      _ = ε ^ 2 * E / 64 := by ring
  have hsum : ε ^ 2 * E / (64 * δ) ≤ I.sumPhi := by
    rw [div_le_iff₀ (by positivity)]
    have : ε ^ 2 * (E / 32) ≤ ε ^ 2 * I.G := mul_le_mul_of_nonneg_left hG (by positivity)
    nlinarith [I.sampling, I.ord_le]
  have hfinal : π * ε ^ 2 * E / (32 * δ) = 2 * π * (ε ^ 2 * E / (64 * δ)) := by
    field_simp; ring
  rw [hfinal]
  nlinarith [I.explicit_formula, Real.pi_pos]

/-- Proposition `prop:everywindow`: if every test function of the window admits the named inputs,
then `λ(L) = inf q_L[f]/‖f‖² ≥ π ε² e^{-8L(1+κ)T} / (32 δ)`. -/
theorem everywindow {L κ T δ ε m : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hT : 1 ≤ T) (hδ : 0 < δ)
    (hε : 0 < ε) (hε1 : ε < 1) (hm : mRHS L κ T δ ε ≤ m)
    (S : Set ℝ) (hS : S.Nonempty)
    (hinputs : ∀ r ∈ S, ∃ I : EveryWindowInputs L κ T δ ε m, I.ratio = r) :
    π * ε ^ 2 * Real.exp (-8 * L * (1 + κ) * T) / (32 * δ) ≤ sInf S := by
  apply le_csInf hS
  intro r hr
  obtain ⟨I, rfl⟩ := hinputs r hr
  exact everywindow_ratio hL hκ hT hδ hε hε1 hm I

end WeilBounds
