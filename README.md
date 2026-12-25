# Hilbert–Pólya operator in the torus-node model: Lean project, reproduction scripts and certificates

Repository: https://github.com/s6ygleee/hilbert-polya-lean4 (release v1.3.0). The Lean project is a partial
formalization: it does not prove the Riemann hypothesis or formalize the whole paper;
`lean/paper_lean_map.json` states the status of every item.

Code and data accompanying the paper *A geometric and physical model for the Hilbert–Pólya operator:
the torus-node vacuum, the rate of realization and shape resonances* (Y. Lee, 2026). The paper itself is
published separately (https://doi.org/10.5281/zenodo.24651294, all versions) and is not part of this repository.
The folder `lean_bounds/` accompanies the companion paper *Explicit lower bounds for the smallest value of Weil's
form on every window* (Y. Lee, 2026, https://doi.org/10.5281/zenodo.25623313), which also uses the scripts in `reproduction/`.

Project page: [https://s6ygleee.github.io/torus-node/hilbert-polya.html](https://s6ygleee.github.io/torus-node/hilbert-polya.html)
(the argument in five steps, what can be checked, where to report).

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/s6ygleee/hilbert-polya-lean4)
The container installs Lean, the Mathlib caches and the Python packages; then follow "Checking the results" below.

## Contents

| Path | Content |
|---|---|
| `lean/` | Lean 4 project, release v1.0.0 (Lean 4.36.0, Mathlib v4.36.0). See `lean/README.md`. |
| `lean_bounds/` | Lean 4 project `WeilBounds` for the companion paper: the deductions of its lower bounds on every window, the barrier, the width bound, the elementary steps of its Theorem D and the skeleton of its Theorem A, from named analytic inputs (45 audited declarations). See `lean_bounds/README.md`. |
| `reproduction/` | Python scripts for every numerical value quoted in the paper, with their JSON results; `reproduction/manifest.json` lists them with their evidence class |
| `certificate_log3/` | The outward-rounded interval certificate of odd Weil positivity on the window of half-width log 3, with its replay script |

The large intermediate matrices of `certificate_log3/` (44 files, about 730 MB) are not stored in
Git. The complete folder, including them, is attached to the GitHub release v1.0.0 as
`certificate_log3.tar.gz` (https://github.com/s6ygleee/hilbert-polya-lean4/releases/tag/v1.0.0); the release is archived on Zenodo.
`certificate_log3/SHA256SUMS.json` lists the hashes of all files.

## Checking the results

- Lean: `cd lean && lake exe cache get && lake build WindowWeil AxiomAudit`, then
  `python scripts/check_axioms.py`. The audit admits only `propext`, `Quot.sound` and `Classical.choice`.
- Lean, companion paper: `cd lean_bounds && lake exe cache get && lake build && lake env lean AxiomAudit.lean`.
- Independent kernels: the workflow `.github/workflows/lean-kernels.yml` runs the comparator of
  `Challenge.lean` against `Solution.lean` with the Lean paranoid, lean4lean, nanoda, con-leche, con-ron and
  default kernels on the proof closure.
- Numerics: Python 3.12 with `mpmath` (and `numpy`, `python-flint` for the certificates); see
  `reproduction/README.md` and `certificate_log3/README.md`. Theorem A: three commands in
  `reproduction/README.md` (about 5 minutes). Theorem B: `python certificate_log3/replay_log3.py DIR`
  (about 5 minutes; `--fresh` regenerates every row, about 45 minutes).

## What is verified

Appendix C of the paper states the scope of the Lean verification: the cited declarations, the
dependency chain of all theorem-like items of the paper from named external inputs, and the items
whose deductions are proved concretely. `lean/paper_lean_map.json` records, for each item, the
inputs used and what remains open. It is not a complete formalization of the paper.

## Added in release v1.3.0

- `lean_bounds/`: new modules `Kaiser`, `Barrier`, `WidthLower` and `TheoremD`; `OutsideEnergy`, `EveryWindow` and
  `Corollary` revised (the corollary now proves the gap condition for all `t >= T1`); the axiom audit covers 45
  declarations and the CI requires all of them.
- `reproduction/`: new `kaiser_check.py` and `barrier_check.py`; `outside_energy_check.py` and
  `everywindow_T1.py` revised.
- `lean/` and `certificate_log3/` are unchanged from release v1.2.0.

## Added in release v1.2.0

- `lean_bounds/`: the Lean project `WeilBounds` described above.
- `.github/workflows/lean-kernels.yml`: continuous verification with the independent kernels.
- `lean/`, `reproduction/` and `certificate_log3/` are unchanged from release v1.1.1.

## Licenses

Code: MIT. Data: CC BY 4.0. See `LICENSES.md`.
