# WeilBounds

Lean 4 formalization of the deductions in *Effective two-sided bounds for the smallest value of Weil's
form on windows*. Analytic inputs and certified numerical values enter as hypotheses; every step between
them is proved. The axiom audit (`AxiomAudit.lean`) admits only `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry`.

Toolchain: Lean v4.36.0, Mathlib v4.36.0 (pinned in `lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

## Statements and declarations

| Paper | Declaration | Inputs taken as hypotheses |
|---|---|---|
| Lemma `lem:outside` | `outside_energy`, `amgm_step`, `harmonic_measure_half` | Poisson bound for `log|G|`, Jensen, Cauchy-Schwarz step, Plancherel at height `a` |
| Lemma `lem:sampling` | `sampling_deduction` | Wirtinger on half-cells, Bernstein |
| Proposition `prop:everywindow` | `everywindow`, `everywindow_ratio`, `cutoff_mass`, `cutoff_tail`, `eta_le_half`, `grid_bound`, `grid_part` | the two lemmas, `|φ| ≤ (L/π)^{1/2}`, explicit formula under RH |
| Corollary `cor:everywindow` | `B_lower`, `B_upper`, `gap_condition`, `prefactor`, `explicit_form`, `corollary_large`, `corollary_small` | Riemann-von Mangoldt, bound for `θ'`, bound for `S` under RH, monotonicity of `λ` |
| Theorem `thm:A`, (A2) | `one_zero_factor` | none |
| Theorem `thm:A`, (A5) and `A*` | `g_le`, `g_mono`, `Astar_cell`, `Astar_far` | none |
| Theorem `thm:A`, `L ≥ 13` | `thmA_large` | (A5) bound, `α_min ≥ 0.2269`, `R(L) ≤ 8.11 L²` |
| Theorem `thm:A`, `3 ≤ L ≤ 13` | `thmA_grid`, `gridCells_ok`, `gridCells_cover` | the fifteen certified values of `R1_check_grid.jsonl`, monotonicity of `λ` |
