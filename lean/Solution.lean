import WindowWeil

/-!
# Proofs of the integrated-paper challenge

Declaration names and types intentionally match `Challenge.lean`. The two
modules are compared externally and are never imported together.
-/

namespace IntegratedPaper

theorem indicator_le_quadratic (kappa d : Real)
    (hk0 : 0 <= kappa) (hk1 : kappa <= 1) (hd : 0 < d) :
    (if d <= kappa then (1 : Real) else 0) <=
      kappa + kappa * (1 - kappa) / d :=
  WindowWeil.indicator_le_quadratic kappa d hk0 hk1 hd

theorem codim_constant (beta m0 : Real) (h : 0 < beta - m0) :
    beta - (beta - m0) * (beta / (2 * (beta - m0))) = beta / 2 :=
  WindowWeil.codim_constant beta m0 h

theorem residual_nonnegative {T W : Type*}
    (qT : T -> Real) (qW : W -> Real) (phi : T -> W) (residual : T -> Real)
    (hdecomp : forall u, qT u = qW (phi u) + residual u)
    (hweil : forall w, 0 <= qW w)
    (hresidual : forall u, 0 <= residual u) :
    forall u, 0 <= qT u :=
  WindowWeil.Transfer.residual_nonnegative
    qT qW phi residual hdecomp hweil hresidual

theorem positive_short {P Q : Type*}
    (full : P -> Q -> Real) (short : P -> Real) (minimizer : P -> Q)
    (hidentify : forall x, short x = full x (minimizer x))
    (hfull : forall x y, 0 <= full x y) :
    forall x, 0 <= short x :=
  WindowWeil.Transfer.positive_short full short minimizer hidentify hfull

theorem cofinal_nonnegative {U I : Type*}
    (q : I -> U -> Real) (qGlobal : U -> Real) (scale : U -> I)
    (hagree : forall u, qGlobal u = q (scale u) u)
    (hpositive : forall i u, 0 <= q i u) :
    forall u, 0 <= qGlobal u :=
  WindowWeil.Transfer.cofinal_nonnegative q qGlobal scale hagree hpositive

theorem width_double_exponential (L lam c ehat kappa delta : Real)
    (hlam0 : 0 <= lam)
    (hcollapse : lam <= Real.exp (-(0.22 : Real) * L * Real.exp L))
    (hc : c <= lam / ehat ^ 2) (hkd : 0 < kappa * delta)
    (he : kappa * delta <= |ehat|) :
    c <= Real.exp (-(0.22 : Real) * L * Real.exp L) /
      (kappa * delta) ^ 2 :=
  WindowWeil.Chain.width_double_exponential
    L lam c ehat kappa delta hlam0 hcollapse hc hkd he

theorem wave_shape_lower_bound (s x : Real) :
    2 <= Real.exp (-s / 2) +
      Real.sqrt (Real.exp s + x ^ 2 * Real.exp (-s)) :=
  TorusModel.wave_shape_lower_bound s x


theorem scale_free_exp_iff (beta : Real) :
    (forall r t : Real,
      Real.exp ((1 - beta) * (r + t)) = Real.exp ((1 - beta) * r)) ↔
      beta = 1 :=
  WindowWeil.Arithmetic.scale_free_exp_iff beta

theorem critical_line_of_selfAdjoint_HP_candidate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace Complex H] [CompleteSpace H]
    {xi : Complex -> Complex} {isZero : Complex -> Prop}
    {zeroMultiplicity : Complex -> Nat}
    (candidate : WindowWeil.Interfaces.HilbertPolyaCandidate
      H xi isZero zeroMultiplicity) :
    forall z, isZero z -> z.re = (1 / 2 : Real) :=
  candidate.critical_line

theorem no_uniform_gap_of_exact_transfer {I : Type*}
    (bottomT bottomW bound : I -> Real)
    (hexact : forall i, bottomT i = bottomW i)
    (hbound : forall i, bottomW i <= bound i) :
    forall i, bottomT i <= bound i :=
  WindowWeil.Spectral.no_uniform_gap_of_exact_transfer
    bottomT bottomW bound hexact hbound

theorem resonance_sign_identity (beta gamma : Real) :
    (((beta : Complex) - (gamma : Complex) * Complex.I) / 2) =
      (1 / 2 : Complex) - Complex.I *
        (((gamma / 2 : Real) : Complex) -
          (((1 - beta) / 2 : Real) : Complex) * Complex.I) :=
  WindowWeil.Resonance.lower_pole_identity beta gamma

theorem jump_weightedGram_nonnegative {Γ I : Type*} [Fintype Γ] [Fintype I]
    (weight : Γ → Real) (vector : Γ → I → Complex) (coeff : I → Complex)
    (hweight : ∀ γ, 0 ≤ weight γ) :
    0 ≤ ∑ γ, weight γ * Complex.normSq (∑ i, coeff i * vector γ i) :=
  WindowWeil.JumpHamiltonian.weightedGram_nonnegative
    weight vector coeff hweight

theorem continuous_clock_eq_log
    (clock : Real → Real)
    (hmul : ∀ x y : Real, 0 < x → 0 < y →
      clock (x * y) = clock x + clock y)
    (hcontinuous : Continuous clock)
    (hnormalized : clock 2 = Real.log 2) :
    ∀ x : Real, 0 < x → clock x = Real.log x :=
  WindowWeil.JumpHamiltonian.continuous_clock_eq_log
    clock hmul hcontinuous hnormalized


theorem shearFreePairs_card (n : Nat) :
    n.divisorsAntidiagonal.card = n.divisors.card :=
  WindowWeil.Hecke.shearFreePairs_card n

theorem fifthPower_lower_bound_incompatible_with_riemann_scale
    (N : Real -> Real) (c B E0 E1 : Real)
    (hc : 0 < c) (hB : 0 <= B)
    (hcount : forall E, E0 <= E -> c * E ^ 5 <= N E)
    (hscaled : forall E, E1 <= E -> 1 < E ->
      N E / (E * Real.log E) <= B) :
    False := by
  exact WindowWeil.CountingObstruction.fifthPower_lower_bound_incompatible_with_riemann_scale
    N c B E0 E1 hc hB hcount hscaled

theorem counting_growth_conflicts_with_finite_normalized_limit
    (N : Real -> Real) (c E0 alpha a : Real)
    (hc : 0 < c) (halpha : 5 <= alpha)
    (hcount : forall E, E0 <= E -> 1 <= E ->
      c * Real.rpow E alpha <= N E)
    (hlimit : Filter.Tendsto
      (fun E : Real => N E / (E * Real.log E)) Filter.atTop (nhds a)) :
    False :=
  WindowWeil.CountingObstruction.rpow_lower_bound_incompatible_with_finite_normalized_limit
    N c E0 alpha a hc halpha hcount hlimit

theorem oscillator_counting_exponent_ge_five (n : Nat) (hn : 0 < n) :
    5 <= 11 * (n : Real) / 2 :=
  WindowWeil.CountingObstruction.oscillatorExponent_ge_five n hn

theorem rotor_counting_exponent_ge_five (n : Nat) (hn : 0 < n) :
    5 <= 6 * (n : Real) :=
  WindowWeil.CountingObstruction.rotorExponent_ge_five n hn

theorem oscillator_counting_growth_conflicts_with_finite_normalized_limit
    (N : Real -> Real) (c E0 a : Real) (n : Nat) (hn : 0 < n)
    (hc : 0 < c)
    (hcount : forall E, E0 <= E -> 1 <= E ->
      c * Real.rpow E (11 * (n : Real) / 2) <= N E)
    (hlimit : Filter.Tendsto
      (fun E : Real => N E / (E * Real.log E)) Filter.atTop (nhds a)) :
    False :=
  WindowWeil.CountingObstruction.oscillator_counting_growth_conflicts_with_finite_normalized_limit
    N c E0 a n hn hc hcount hlimit

theorem rotor_counting_growth_conflicts_with_finite_normalized_limit
    (N : Real -> Real) (c E0 a : Real) (n : Nat) (hn : 0 < n)
    (hc : 0 < c)
    (hcount : forall E, E0 <= E -> 1 <= E ->
      c * Real.rpow E (6 * (n : Real)) <= N E)
    (hlimit : Filter.Tendsto
      (fun E : Real => N E / (E * Real.log E)) Filter.atTop (nhds a)) :
    False :=
  WindowWeil.CountingObstruction.rotor_counting_growth_conflicts_with_finite_normalized_limit
    N c E0 a n hn hc hcount hlimit

theorem affine_counting_growth_conflicts_with_finite_normalized_limit
    (N : Real -> Real) (c E0 alpha a b limit : Real)
    (hc : 0 < c) (ha : 0 < a) (halpha : 5 <= alpha)
    (hcount : forall x, E0 <= x -> 1 <= x ->
      c * Real.rpow x alpha <= N x)
    (hlimit : Filter.Tendsto
      (fun E : Real => N ((E - b) / a) / (E * Real.log E))
      Filter.atTop (nhds limit)) :
    False :=
  WindowWeil.CountingObstruction.affine_rescaling_count_conflicts_with_finite_normalized_limit
    N c E0 alpha a b limit hc ha halpha hcount hlimit

end IntegratedPaper
