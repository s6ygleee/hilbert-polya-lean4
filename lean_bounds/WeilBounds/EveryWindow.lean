/-
Proposition `prop:everywindow` (effective lower bound on every window, Kaiser-Bessel cutoff).

The analytic inputs are hypotheses, collected in `EveryWindowInputs`: Lemma `lem:sampling`, the
height of the cutoff, Lemma `lem:outside` with `a = (1+κ)T`, the grid estimate, `|g| ≤ |φ|`, and the
explicit formula under RH. Proved here: the grid count, the bound `η ≤ 1/2`, the grid part from the
choice `(eq:alphachoice)` of `α`, and the assembly `λ(L) ≥ π ε² E/(4δ)`.
-/
import Mathlib

namespace WeilBounds

open Real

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

/-- The grid part from `(eq:alphachoice)`: if `η ≤ √(π ε² E/(24 L T))` and `δ ≤ T`, then
`η² (2T+δ) L/π ≤ ε² E/8`. -/
theorem grid_small {η ε E L T δ : ℝ} (hL : 0 < L) (hT : 0 < T) (hδ : 0 < δ) (hδT : δ ≤ T)
    (hE : 0 ≤ E) (hη0 : 0 ≤ η) (hη : η ≤ Real.sqrt (π * ε ^ 2 * E / (24 * L * T))) :
    η ^ 2 * (2 * T + δ) * L / π ≤ ε ^ 2 * E / 8 := by
  have hpi : 0 < π := Real.pi_pos
  have hx : 0 ≤ π * ε ^ 2 * E / (24 * L * T) := by positivity
  have hη2 : η ^ 2 ≤ π * ε ^ 2 * E / (24 * L * T) := by
    have h := mul_self_le_mul_self hη0 hη
    rw [Real.mul_self_sqrt hx] at h; nlinarith
  have h3 : (2 * T + δ) * L / π ≤ 3 * T * L / π := by
    apply div_le_div_of_nonneg_right _ hpi.le; nlinarith
  calc η ^ 2 * (2 * T + δ) * L / π = η ^ 2 * ((2 * T + δ) * L / π) := by ring
    _ ≤ (π * ε ^ 2 * E / (24 * L * T)) * (3 * T * L / π) :=
        mul_le_mul hη2 h3 (by positivity) hx
    _ = ε ^ 2 * E / 8 := by field_simp; ring

/-- `η ≤ 1/2` follows from `(eq:alphachoice)` when `E ≤ 1`, `ε ≤ 1` and `T ≥ π/L`. -/
theorem eta_half {η ε E L T : ℝ} (hL : 0 < L) (hT : π / L ≤ T) (hE0 : 0 ≤ E) (hE : E ≤ 1)
    (hε : ε ^ 2 ≤ 1) (hη : η ≤ Real.sqrt (π * ε ^ 2 * E / (24 * L * T))) : η ≤ 1 / 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hLT : π ≤ L * T := by rw [div_le_iff₀ hL] at hT; linarith
  have hx : π * ε ^ 2 * E / (24 * L * T) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by nlinarith)]
    have : π * ε ^ 2 * E ≤ π := by
      have h1 : ε ^ 2 * E ≤ 1 := by nlinarith [sq_nonneg ε]
      nlinarith
    nlinarith
  have hs : Real.sqrt (π * ε ^ 2 * E / (24 * L * T)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  linarith

/-- Named analytic inputs of `prop:everywindow` for one test function, normalized by `‖φ‖ = 1`.
`ratio` is the Rayleigh quotient `q_L[f]/‖f‖²` of that test function. -/
structure EveryWindowInputs (L κ T δ ε E : ℝ) where
  /-- `‖g‖²`, the outside energy beyond `(1+κ)T`, the grid and ordinate parts, `Σ |φ(γ)|²`,
  the height of the cutoff on `[-T, T]` and the Rayleigh quotient. -/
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
  /-- Lemma `lem:outside` with `a = (1+κ)T` and `L d = 1/4`. -/
  outside : E ≤ Out
  eta_nonneg : 0 ≤ η
  /-- `η` is the Kaiser-Bessel tail, bounded by `(eq:alphachoice)`. -/
  eta_le : η ≤ Real.sqrt (π * ε ^ 2 * E / (24 * L * T))
  /-- Lemma `grid_part`. -/
  grid_le : Grid ≤ η ^ 2 * (2 * T + δ) * L / π
  /-- `|g| ≤ |φ|` and weights at most `δ`. -/
  ord_le : Ord ≤ δ * sumPhi
  /-- The explicit formula under RH with `m_γ ≥ 1` and `‖φ‖² = 2π ‖f‖²`. -/
  explicit_formula : 2 * π * sumPhi ≤ ratio

/-- Proposition `prop:everywindow` for one test function: `q_L[f]/‖f‖² ≥ π ε² E/(4δ)`. -/
theorem everywindow_ratio {L κ T δ ε E : ℝ} (hL : 0 < L) (hT : π / L ≤ T) (hδ : 0 < δ)
    (hδT : δ ≤ T) (hε : 0 < ε) (hε1 : ε < 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (I : EveryWindowInputs L κ T δ ε E) :
    π * ε ^ 2 * E / (4 * δ) ≤ I.ratio := by
  have hpi : 0 < π := Real.pi_pos
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hη := eta_half hL hT hE0 hE1 (by nlinarith) I.eta_le
  have hG : E / 4 ≤ I.G := by
    have h1 : (1 : ℝ) / 4 ≤ (1 - I.η) ^ 2 := by nlinarith [I.eta_nonneg]
    nlinarith [I.g_ge, mul_le_mul h1 I.outside hE0 (by positivity)]
  have hgrid : I.Grid ≤ ε ^ 2 * E / 8 :=
    le_trans I.grid_le (grid_small hL hT0 hδ hδT hE0 I.eta_nonneg I.eta_le)
  have hsum : ε ^ 2 * E / (8 * δ) ≤ I.sumPhi := by
    rw [div_le_iff₀ (by positivity)]
    have : ε ^ 2 * (E / 4) ≤ ε ^ 2 * I.G := mul_le_mul_of_nonneg_left hG (by positivity)
    nlinarith [I.sampling, I.ord_le]
  have hfinal : π * ε ^ 2 * E / (4 * δ) = 2 * π * (ε ^ 2 * E / (8 * δ)) := by
    field_simp; ring
  rw [hfinal]
  nlinarith [I.explicit_formula]

/-- Proposition `prop:everywindow`: if every test function of the window admits the named inputs,
then `λ(L) = inf q_L[f]/‖f‖² ≥ π ε² E/(4δ)`. -/
theorem everywindow {L κ T δ ε E : ℝ} (hL : 0 < L) (hT : π / L ≤ T) (hδ : 0 < δ)
    (hδT : δ ≤ T) (hε : 0 < ε) (hε1 : ε < 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (S : Set ℝ) (hS : S.Nonempty)
    (hinputs : ∀ r ∈ S, ∃ I : EveryWindowInputs L κ T δ ε E, I.ratio = r) :
    π * ε ^ 2 * E / (4 * δ) ≤ sInf S := by
  apply le_csInf hS
  intro r hr
  obtain ⟨I, rfl⟩ := hinputs r hr
  exact everywindow_ratio hL hT hδ hδT hε hε1 hE0 hE1 I

end WeilBounds
