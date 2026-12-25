# WeilBounds

Lean 4 formalization of the deductions in *Explicit lower bounds for the smallest value of Weil's form
on every window*. Analytic inputs and certified numerical values enter as hypotheses; every step between
them is proved. The axiom audit (`AxiomAudit.lean`) admits only `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry`.

Toolchain: Lean v4.36.0, Mathlib v4.36.0 (pinned in `lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

## Statements and declarations

| Module | Paper | Declaration | Inputs taken as hypotheses |
|---|---|---|---|
| `OutsideEnergy` | Lemma `lem:outside` | `kernel_bound`, `avg_kernel`, `outside_final`, `K_quarter`, `outside_energy`, `outside_energy_quarter` | Poisson bound for `log|G|`, Jensen, Cauchy-Schwarz step, Plancherel at height `a` |
| `Kaiser` | Kaiser-Bessel cutoff | `kaiser_sqrt_ge`, `kaiser_sinh_ge`, `kaiser_mass`, `kaiser_tail_ratio` | Paley-Wiener (type 1), `|F(u)|² ≤ 1/(u²-α²)` for `|u| > α` and its integral, monotonicity of `sinh r / r` |
| `Sampling` | Lemma `lem:sampling` | `sampling_deduction` | Wirtinger on half-cells, Bernstein |
| `EveryWindow` | Proposition `prop:everywindow` | `everywindow`, `everywindow_ratio`, `eta_half`, `grid_part`, `grid_small` | the two lemmas, `|φ| ≤ (L/π)^{1/2}`, explicit formula under RH |
| `Corollary` | Corollary `cor:everywindow` | `B_lower`, `B_upper`, `EW_bounds`, `alpha_admissible`, `prefactor`, `gap_condition`, `explicit_form`, `corollary_large`, `corollary_small` | Riemann-von Mangoldt, bound for `θ'`, bound for `S` under RH, monotonicity of `λ` |
| `Barrier` | Proposition `prop:barrier` | `cluster_deviation`, `increment_le`, `half_cell`, `window_decay`, `decay_shift`, `barrier_ratio` | bound for `θ'` (Stirling), concavity in `log t`, count above `x_K`, `sin u/u ≥ e^{-u²/5}` |
| `WidthLower` | Proposition `prop:widthlower` | `width_lower` | `W[g] ≥ 2|ĝ(γ)|²` under RH, `W[g] ≥ λ(L)‖g‖²`, Bernstein |
| `TheoremD` | Theorem `thm:D`, Lemmas `lem:goodset`, `lem:remez` | `bad_mass`, `zero_count`, `enough_points`, `bad_measure`, `threshold`, `separated_gap` | Beurling-Selberg bounds for `S` (CCM13), Montgomery-Vaughan, Bernstein, Taylor, Jensen, Harnack, Lagrange interpolation |
| `TheoremA` | Theorem `thm:A`, (A2) | `one_zero_factor` | none |
| `TheoremA` | Theorem `thm:A`, (A5) and `A*` | `g_le`, `g_mono`, `Astar_cell`, `Astar_far` | none |
| `TheoremA` | Theorem `thm:A`, `L ≥ 13` | `thmA_large` | (A5) bound, `α_min ≥ 0.2269`, `R(L) ≤ 8.11 L²` |
| `TheoremA` | Theorem `thm:A`, `3 ≤ L ≤ 13` | `thmA_grid`, `gridCells_ok`, `gridCells_cover` | the fifteen certified values of `R1_check_grid.jsonl`, monotonicity of `λ` |

`TheoremD` uses the constant `21 B W` for the number of zeros (`zero_count`, valid for `BW ≥ 1`) and
assumes `bW ≥ 2` in `enough_points` (in the application `b ≥ 1` and `W ≥ 16`).
