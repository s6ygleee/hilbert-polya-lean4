/-
Theorem `thm:A` (unconditional upper bound `λ(L) ≤ exp(-0.22 L e^L)` for `L ≥ 3`): the deductive
skeleton.

Proved here: the per-zero bound of (A2); the inequality `g(s) ≤ 2 + 2 log s` and the monotonicity of
`g` used in (A5) and for the constant `A*`; the cell and far bounds for `A*`; the closing step for
`L ≥ 13` from `α(L) ≥ 0.2269` and `R(L) ≤ 8.11 L²`; and the covering of `3 ≤ L ≤ 13` by the fifteen
certified grid values and the monotonicity of `λ`.

Named inputs (hypotheses): the explicit formula and zero counting behind (A1)-(A5), the interval
arithmetic values (Table `tab:A` and `R1_check_grid.jsonl`), the certified bound `α_min ≥ 0.2269`
(from the interval bound for `A*`), and `R(L) ≤ 8.11 L²`.
-/
import Mathlib

namespace WeilBounds

open Real

/-! ### (A2): one zero -/

/-- For `|Im z|, |Im t| < 1/2`, `0 < u = Re t < x = Re z`:
`|1 - z²/t²| ≤ ((x+1)² - u²)/u²`. -/
theorem one_zero_factor {z t : ℂ} (hu : 0 < t.re) (hux : t.re < z.re)
    (hz : |z.im| < 1 / 2) (ht : |t.im| < 1 / 2) :
    ‖1 - z ^ 2 / t ^ 2‖ ≤ ((z.re + 1) ^ 2 - t.re ^ 2) / t.re ^ 2 := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  set x := z.re
  set u := t.re
  have hid : 1 - z ^ 2 / t ^ 2 = (t - z) * (t + z) / t ^ 2 := by
    field_simp; ring
  have hnorm_t : u ≤ ‖t‖ := by
    have := Complex.abs_re_le_norm t
    rw [abs_of_pos hu] at this; exact this
  have h1 : ‖t - z‖ ≤ x - u + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (t - z)
    have hre : |(t - z).re| = x - u := by
      rw [Complex.sub_re, abs_of_neg (by linarith)]; ring
    have him : |(t - z).im| ≤ 1 := by
      rw [Complex.sub_im]
      calc |t.im - z.im| ≤ |t.im| + |z.im| := abs_sub _ _
        _ ≤ 1 := by linarith
    linarith
  have h2 : ‖t + z‖ ≤ x + u + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (t + z)
    have hre : |(t + z).re| = x + u := by
      rw [Complex.add_re, abs_of_pos (by linarith)]; ring
    have him : |(t + z).im| ≤ 1 := by
      rw [Complex.add_im]
      calc |t.im + z.im| ≤ |t.im| + |z.im| := abs_add_le _ _
        _ ≤ 1 := by linarith
    linarith
  rw [hid, norm_div, norm_mul, norm_pow]
  have hu2 : 0 < u ^ 2 := by positivity
  have hden : u ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ hu.le hnorm_t 2
  have hnum : ‖t - z‖ * ‖t + z‖ ≤ (x + 1) ^ 2 - u ^ 2 := by
    calc ‖t - z‖ * ‖t + z‖ ≤ (x - u + 1) * (x + u + 1) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      _ = (x + 1) ^ 2 - u ^ 2 := by ring
  calc ‖t - z‖ * ‖t + z‖ / ‖t‖ ^ 2 ≤ ((x + 1) ^ 2 - u ^ 2) / ‖t‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((x + 1) ^ 2 - u ^ 2) / u ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith) hu2 hden

/-! ### The function `g` -/

/-- `g(s) = (1+s) log(1+s) - (s-1) log(s-1)`; at `s = 1` this is `2 log 2`. -/
noncomputable def gfun (s : ℝ) : ℝ := (1 + s) * Real.log (1 + s) - (s - 1) * Real.log (s - 1)

/-- `φ(t) = (1+t) log(1+t) - (1-t) log(1-t) - 2t ≤ 0` on `[0, 1)`, since `φ(0) = 0` and
`φ'(t) = log(1 - t²) ≤ 0`. -/
theorem phi_nonpos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t) - 2 * t ≤ 0 := by
  let φ : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t) - 2 * t
  have hcont : ContinuousOn φ (Set.Ico 0 1) := by
    have c1 : Continuous fun t : ℝ => (1 + t) * Real.log (1 + t) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have c2 : Continuous fun t : ℝ => (1 - t) * Real.log (1 - t) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact ((c1.sub c2).sub (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ x ∈ interior (Set.Ico (0:ℝ) 1),
      HasDerivAt φ (Real.log (1 + x) + Real.log (1 - x)) x := by
    intro x hx
    rw [interior_Ico] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have d1 : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := by
      have hA : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hB : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := hA.log hx1.ne'
      exact hA.mul hB
    have d2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x := by
      have hA : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hB : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := hA.log hx2.ne'
      exact hA.mul hB
    have d3 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have := (d1.sub d2).sub d3
    convert this using 1
    field_simp
    ring
  have hanti : AntitoneOn φ (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont
    · intro x hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Ico] at hx
      rw [← Real.log_mul (by linarith [hx.1]) (by linarith [hx.2])]
      apply Real.log_nonpos (by nlinarith [hx.1, hx.2])
      nlinarith [hx.1]
  have h := hanti (show (0:ℝ) ∈ Set.Ico 0 1 by simp) (show t ∈ Set.Ico 0 1 from ⟨ht0, ht1⟩) ht0
  simpa [φ] using h

/-- `g(s) ≤ 2 + 2 log s` for `s ≥ 1`. -/
theorem g_le {s : ℝ} (hs : 1 ≤ s) : gfun s ≤ 2 + 2 * Real.log s := by
  have hs0 : 0 < s := by linarith
  set t := 1 / s with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one hs0]; exact hs
  rcases ht1.lt_or_eq with ht1 | ht1
  · have hφ := phi_nonpos ht0.le ht1
    have h1 : 1 + s = s * (1 + t) := by rw [htdef, mul_add, mul_one, mul_one_div_cancel hs0.ne']; ring
    have h2 : s - 1 = s * (1 - t) := by rw [htdef, mul_sub, mul_one, mul_one_div_cancel hs0.ne']
    have hpos2 : 0 < 1 - t := by linarith
    have e1 : Real.log (1 + s) = Real.log s + Real.log (1 + t) := by
      rw [h1, Real.log_mul hs0.ne' (by linarith)]
    have e2 : Real.log (s - 1) = Real.log s + Real.log (1 - t) := by
      rw [h2, Real.log_mul hs0.ne' hpos2.ne']
    unfold gfun
    rw [e1, e2]
    -- `g(s) - 2 log s = s · ((1+t) log(1+t) - (1-t) log(1-t))` and `s t = 1`
    have hst : s * t = 1 := by rw [htdef]; field_simp
    have key : (1 + s) * (Real.log s + Real.log (1 + t)) - (s - 1) * (Real.log s + Real.log (1 - t))
        = 2 * Real.log s + s * ((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t)) := by
      rw [h1, h2]; linear_combination (2 * Real.log s) * hst
    rw [key]
    have : s * ((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t)) ≤ s * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0.le
    nlinarith [hst]
  · -- `s = 1`: `g(1) = 2 log 2 ≤ 2`
    have : s = 1 := by rw [htdef] at ht1; field_simp at ht1; linarith
    subst this
    unfold gfun; norm_num
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith

/-- `g` is non-decreasing on `[1, ∞)`: `g'(s) = log((s+1)/(s-1)) > 0`. -/
theorem g_mono : MonotoneOn gfun (Set.Ici 1) := by
  have hcont : ContinuousOn gfun (Set.Ici 1) := by
    have c1 : Continuous fun s : ℝ => (1 + s) * Real.log (1 + s) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have c2 : Continuous fun s : ℝ => (s - 1) * Real.log (s - 1) :=
      Real.continuous_mul_log.comp (continuous_id.sub continuous_const)
    exact (c1.sub c2).continuousOn
  have hderiv : ∀ x ∈ interior (Set.Ici (1:ℝ)),
      HasDerivAt gfun (Real.log (1 + x) - Real.log (x - 1)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hx2 : 0 < x - 1 := by linarith [Set.mem_Ioi.mp hx]
    have hA : HasDerivAt (fun s : ℝ => 1 + s) 1 x := (hasDerivAt_id x).const_add 1
    have hA' : HasDerivAt (fun s : ℝ => s - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hB : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + x)) x := hA.log hx1.ne'
    have hB' : HasDerivAt (fun s : ℝ => Real.log (s - 1)) (1 / (x - 1)) x := hA'.log hx2.ne'
    have := (hA.mul hB).sub (hA'.mul hB')
    show HasDerivAt (fun s : ℝ => (1 + s) * Real.log (1 + s) - (s - 1) * Real.log (s - 1)) _ x
    convert this using 1
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
  · intro x hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hderiv x hx).deriv]
    rw [interior_Ici] at hx
    have hx' : 1 < x := hx
    have : Real.log (x - 1) ≤ Real.log (1 + x) := Real.log_le_log (by linarith) (by linarith)
    linarith

/-! ### The constant `A*` -/

/-- On a cell `[a, b] ⊂ [1, ∞)` the bracket `q g(s) - 2ϱ log s` is at most `q g(b) - 2ϱ log a`. -/
theorem Astar_cell {q ϱ a b s : ℝ} (hq : 0 ≤ q) (hϱ : 0 ≤ ϱ) (ha : 1 ≤ a) (has : a ≤ s)
    (hsb : s ≤ b) :
    q * gfun s - 2 * ϱ * Real.log s ≤ q * gfun b - 2 * ϱ * Real.log a := by
  have hg : gfun s ≤ gfun b :=
    g_mono (show s ∈ Set.Ici (1:ℝ) from le_trans ha has) (show b ∈ Set.Ici (1:ℝ) by
      simp only [Set.mem_Ici]; linarith) hsb
  have hl : Real.log a ≤ Real.log s := Real.log_le_log (by linarith) has
  nlinarith

/-- Beyond `S ≥ 1`, with `ϱ ≥ q ≥ 0`, the bracket is at most `2q - 2(ϱ - q) log S`. -/
theorem Astar_far {q ϱ S s : ℝ} (hq : 0 ≤ q) (hϱq : q ≤ ϱ) (hS : 1 ≤ S) (hSs : S ≤ s) :
    q * gfun s - 2 * ϱ * Real.log s ≤ 2 * q - 2 * (ϱ - q) * Real.log S := by
  have hg := g_le (le_trans hS hSs)
  have hl : Real.log S ≤ Real.log s := Real.log_le_log (by linarith) hSs
  have : q * gfun s ≤ q * (2 + 2 * Real.log s) := mul_le_mul_of_nonneg_left hg hq
  nlinarith

/-! ### Closing step for `L ≥ 13` -/

theorem exp13_ge : (442000 : ℝ) ≤ Real.exp 13 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h13 : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
  have : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) he.le 13
  rw [h13]; nlinarith

/-- `e^L / L ≥ e^{13}/13` for `L ≥ 13`. -/
theorem expL_over_L {L : ℝ} (hL : 13 ≤ L) : Real.exp 13 / 13 * L ≤ Real.exp L := by
  have h : Real.exp L = Real.exp 13 * Real.exp (L - 13) := by rw [← Real.exp_add]; ring_nf
  have h1 : 1 + (L - 13) ≤ Real.exp (L - 13) := by linarith [Real.add_one_le_exp (L - 13)]
  have h13 := exp13_ge
  rw [h]
  have : Real.exp 13 / 13 * L ≤ Real.exp 13 * (1 + (L - 13)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith [Real.exp_pos 13]

/-- Theorem A for `L ≥ 13` from (A5): with `η = 0.01`, `L' = L - 2η`, `T = e^{L'}`,
`ln λ ≤ -L' T α + R`, `α ≥ 0.2269` and `R ≤ 8.11 L²` give `ln λ ≤ -0.22 L e^L`. -/
theorem thmA_large {L α R lnlam : ℝ} (hL : 13 ≤ L)
    (hA5 : lnlam ≤ -((L - 0.02) * Real.exp (L - 0.02)) * α + R)
    (hα : 0.2269 ≤ α) (hR : R ≤ 8.11 * L ^ 2) :
    lnlam ≤ -0.22 * L * Real.exp L := by
  have hL0 : 0 < L := by linarith
  have heL : 0 < Real.exp L := Real.exp_pos L
  have he02 : 0.98 ≤ Real.exp (-0.02) := by linarith [Real.add_one_le_exp (-0.02 : ℝ)]
  have hsplit : Real.exp (L - 0.02) = Real.exp L * Real.exp (-0.02) := by
    rw [← Real.exp_add]; ring_nf
  -- `L' T ≥ 0.98 (1 - 0.02/13) L e^L`
  have hLT : 0.98 * (1 - 0.02 / 13) * (L * Real.exp L) ≤ (L - 0.02) * Real.exp (L - 0.02) := by
    rw [hsplit]
    have h1 : (1 - 0.02 / 13) * L ≤ L - 0.02 := by nlinarith
    have h2 : 0 ≤ L - 0.02 := by linarith
    have : 0.98 * ((1 - 0.02 / 13) * L) * Real.exp L ≤ Real.exp (-0.02) * (L - 0.02) * Real.exp L := by
      apply mul_le_mul_of_nonneg_right _ heL.le
      exact mul_le_mul he02 h1 (by nlinarith) (by linarith [Real.exp_pos (-0.02 : ℝ)])
    nlinarith
  -- `g₀ = 0.2269 · 0.98 (1 - 0.02/13) - 0.22 ≥ 0.002`
  have hg0 : (0.222 : ℝ) ≤ 0.2269 * (0.98 * (1 - 0.02 / 13)) := by norm_num
  have hLe := expL_over_L hL
  have h13 := exp13_ge
  -- `0.002 e^L ≥ 0.002 (e^{13}/13) L ≥ 8.11 L`
  have hbig : 8.11 * L ^ 2 ≤ 0.002 * L * Real.exp L := by
    have : 8.11 * L ≤ 0.002 * Real.exp L := by
      have : (8.11 : ℝ) * 13 ≤ 0.002 * Real.exp 13 := by nlinarith
      have h2 : 0.002 * (Real.exp 13 / 13 * L) ≤ 0.002 * Real.exp L := by nlinarith
      have h3 : 0.002 * (Real.exp 13 / 13 * L) = (0.002 * Real.exp 13) / 13 * L := by ring
      nlinarith
    nlinarith
  have hpos : 0 ≤ (L - 0.02) * Real.exp (L - 0.02) := by
    have : 0 ≤ L - 0.02 := by linarith
    positivity
  have hαLT : 0.2269 * ((L - 0.02) * Real.exp (L - 0.02)) ≤ α * ((L - 0.02) * Real.exp (L - 0.02)) :=
    mul_le_mul_of_nonneg_right hα hpos
  have hLeL : 0 ≤ L * Real.exp L := by positivity
  nlinarith

/-! ### Covering `3 ≤ L ≤ 13` -/

/-- `e^x ≤ 3^n` for `x ≤ n`. -/
theorem exp_le_three_pow {x : ℝ} {n : ℕ} (hx : x ≤ n) : Real.exp x ≤ 3 ^ n := by
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc Real.exp x ≤ Real.exp n := Real.exp_le_exp.mpr hx
    _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 3 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he n

/-- One grid cell `[a, b]`: if `λ(a) ≤ exp(c)` with `c ≤ -0.22 b 3^n` and `b ≤ n`, then
`λ(L) ≤ exp(-0.22 L e^L)` on `[a, b]`, by monotonicity of `λ` and of `L e^L`. -/
theorem cell_cover {lam : ℝ → ℝ} (hmono : ∀ L L', L ≤ L' → lam L' ≤ lam L)
    {a b c : ℝ} {n : ℕ} (hcert : lam a ≤ Real.exp c) (hb : b ≤ n) (ha0 : 0 ≤ a)
    (hc : c ≤ -0.22 * b * 3 ^ n) {L : ℝ} (haL : a ≤ L) (hLb : L ≤ b) :
    lam L ≤ Real.exp (-0.22 * L * Real.exp L) := by
  have hL0 : 0 ≤ L := le_trans ha0 haL
  have h1 : Real.exp L ≤ 3 ^ n := exp_le_three_pow (le_trans hLb hb)
  have h2 : L * Real.exp L ≤ b * 3 ^ n :=
    mul_le_mul hLb h1 (Real.exp_pos L).le (by linarith)
  calc lam L ≤ lam a := hmono a L haL
    _ ≤ Real.exp c := hcert
    _ ≤ Real.exp (-0.22 * L * Real.exp L) := Real.exp_le_exp.mpr (by nlinarith)

/-- The grid `3, 3.5, …, 8, 9, …, 12` with the next point and the exponent `n ≥` next point. -/
def gridCells : List (ℚ × ℚ × ℚ × ℕ) :=
  -- (L_j, certified upper bound for ln λ(L_j) rounded up, L_{j+1}, n)
  [(3, -341.31, 7/2, 4), (7/2, -840.43, 4, 4), (4, -1824.84, 9/2, 5), (9/2, -3749.85, 5, 5),
   (5, -7479.39, 11/2, 6), (11/2, -14676.94, 6, 6), (6, -28538.09, 13/2, 7),
   (13/2, -55202.01, 7, 7), (7, -106462.95, 15/2, 8), (15/2, -204979.72, 8, 8),
   (8, -394283.16, 9, 9), (9, -1457081.74, 10, 10), (10, -5381247.11, 11, 11),
   (11, -19868592.36, 12, 12), (12, -73350820.69, 13, 13)]

/-- Every cell satisfies `c ≤ -0.22 · L_{j+1} · 3^n` (a finite rational check). -/
theorem gridCells_ok : ∀ p ∈ gridCells, p.2.1 ≤ -(22 / 100) * p.2.2.1 * 3 ^ p.2.2.2 := by
  intro p hp
  simp only [gridCells, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num

/-- The cells cover `[3, 13]` without gaps. -/
theorem gridCells_cover {L : ℚ} (hc3 : 3 ≤ L) (h13 : L ≤ 13) :
    ∃ p ∈ gridCells, p.1 ≤ L ∧ L ≤ p.2.2.1 := by
  by_cases hc0 : L ≤ 7/2
  · exact ⟨((3 : ℚ), (-341.31 : ℚ), (7/2 : ℚ), (4 : ℕ)), by simp [gridCells], show ((3 : ℚ)) ≤ L by linarith, show L ≤ ((7/2 : ℚ)) from hc0⟩
  push_neg at hc0
  by_cases hc1 : L ≤ 4
  · exact ⟨((7/2 : ℚ), (-840.43 : ℚ), (4 : ℚ), (4 : ℕ)), by simp [gridCells], show ((7/2 : ℚ)) ≤ L by linarith, show L ≤ ((4 : ℚ)) from hc1⟩
  push_neg at hc1
  by_cases hc2 : L ≤ 9/2
  · exact ⟨((4 : ℚ), (-1824.84 : ℚ), (9/2 : ℚ), (5 : ℕ)), by simp [gridCells], show ((4 : ℚ)) ≤ L by linarith, show L ≤ ((9/2 : ℚ)) from hc2⟩
  push_neg at hc2
  by_cases hc3 : L ≤ 5
  · exact ⟨((9/2 : ℚ), (-3749.85 : ℚ), (5 : ℚ), (5 : ℕ)), by simp [gridCells], show ((9/2 : ℚ)) ≤ L by linarith, show L ≤ ((5 : ℚ)) from hc3⟩
  push_neg at hc3
  by_cases hc4 : L ≤ 11/2
  · exact ⟨((5 : ℚ), (-7479.39 : ℚ), (11/2 : ℚ), (6 : ℕ)), by simp [gridCells], show ((5 : ℚ)) ≤ L by linarith, show L ≤ ((11/2 : ℚ)) from hc4⟩
  push_neg at hc4
  by_cases hc5 : L ≤ 6
  · exact ⟨((11/2 : ℚ), (-14676.94 : ℚ), (6 : ℚ), (6 : ℕ)), by simp [gridCells], show ((11/2 : ℚ)) ≤ L by linarith, show L ≤ ((6 : ℚ)) from hc5⟩
  push_neg at hc5
  by_cases hc6 : L ≤ 13/2
  · exact ⟨((6 : ℚ), (-28538.09 : ℚ), (13/2 : ℚ), (7 : ℕ)), by simp [gridCells], show ((6 : ℚ)) ≤ L by linarith, show L ≤ ((13/2 : ℚ)) from hc6⟩
  push_neg at hc6
  by_cases hc7 : L ≤ 7
  · exact ⟨((13/2 : ℚ), (-55202.01 : ℚ), (7 : ℚ), (7 : ℕ)), by simp [gridCells], show ((13/2 : ℚ)) ≤ L by linarith, show L ≤ ((7 : ℚ)) from hc7⟩
  push_neg at hc7
  by_cases hc8 : L ≤ 15/2
  · exact ⟨((7 : ℚ), (-106462.95 : ℚ), (15/2 : ℚ), (8 : ℕ)), by simp [gridCells], show ((7 : ℚ)) ≤ L by linarith, show L ≤ ((15/2 : ℚ)) from hc8⟩
  push_neg at hc8
  by_cases hc9 : L ≤ 8
  · exact ⟨((15/2 : ℚ), (-204979.72 : ℚ), (8 : ℚ), (8 : ℕ)), by simp [gridCells], show ((15/2 : ℚ)) ≤ L by linarith, show L ≤ ((8 : ℚ)) from hc9⟩
  push_neg at hc9
  by_cases hc10 : L ≤ 9
  · exact ⟨((8 : ℚ), (-394283.16 : ℚ), (9 : ℚ), (9 : ℕ)), by simp [gridCells], show ((8 : ℚ)) ≤ L by linarith, show L ≤ ((9 : ℚ)) from hc10⟩
  push_neg at hc10
  by_cases hc11 : L ≤ 10
  · exact ⟨((9 : ℚ), (-1457081.74 : ℚ), (10 : ℚ), (10 : ℕ)), by simp [gridCells], show ((9 : ℚ)) ≤ L by linarith, show L ≤ ((10 : ℚ)) from hc11⟩
  push_neg at hc11
  by_cases hc12 : L ≤ 11
  · exact ⟨((10 : ℚ), (-5381247.11 : ℚ), (11 : ℚ), (11 : ℕ)), by simp [gridCells], show ((10 : ℚ)) ≤ L by linarith, show L ≤ ((11 : ℚ)) from hc12⟩
  push_neg at hc12
  by_cases hc13 : L ≤ 12
  · exact ⟨((11 : ℚ), (-19868592.36 : ℚ), (12 : ℚ), (12 : ℕ)), by simp [gridCells], show ((11 : ℚ)) ≤ L by linarith, show L ≤ ((12 : ℚ)) from hc13⟩
  push_neg at hc13
  exact ⟨((12 : ℚ), (-73350820.69 : ℚ), (13 : ℚ), (13 : ℕ)), by simp [gridCells], show ((12 : ℚ)) ≤ L by linarith, show L ≤ ((13 : ℚ)) from h13⟩

/-- Theorem A on `[3, 13]` at rational `L`, from the fifteen certified values
`λ(L_j) ≤ exp(c_j)` (Table `tab:A`, `R1_check_grid.jsonl`) and the monotonicity of `λ`. -/
theorem thmA_grid {lam : ℝ → ℝ} (hmono : ∀ L L', L ≤ L' → lam L' ≤ lam L)
    (hcert : ∀ p ∈ gridCells, lam (p.1 : ℝ) ≤ Real.exp (p.2.1 : ℝ))
    {L : ℚ} (h3 : 3 ≤ L) (h13 : L ≤ 13) :
    lam (L : ℝ) ≤ Real.exp (-0.22 * (L : ℝ) * Real.exp (L : ℝ)) := by
  obtain ⟨p, hp, haL, hLb⟩ := gridCells_cover h3 h13
  have hok := gridCells_ok p hp
  have hbn : (p.2.2.1 : ℝ) ≤ (p.2.2.2 : ℝ) := by
    revert hp; simp only [gridCells, List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> subst h <;> norm_num
  have ha0 : (0 : ℝ) ≤ (p.1 : ℝ) := by
    revert hp; simp only [gridCells, List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> subst h <;> norm_num
  have hc : ((p.2.1 : ℚ) : ℝ) ≤ -0.22 * (p.2.2.1 : ℝ) * 3 ^ p.2.2.2 := by
    have : ((p.2.1 : ℚ) : ℝ) ≤ ((-(22 / 100) * p.2.2.1 * 3 ^ p.2.2.2 : ℚ) : ℝ) := by
      exact_mod_cast hok
    push_cast at this; linarith
  exact cell_cover hmono (hcert p hp) hbn ha0 hc (by exact_mod_cast haL) (by exact_mod_cast hLb)

end WeilBounds
