# Integrated paper Lean project

This independent repository formalizes the finite algebraic and
order-theoretic kernels explicitly listed in the integrated paper's
formal-verification appendix. It does **not** claim a Lean proof of RH,
Theorems A--C as full analytic theorems, the torus--Weil dictionary, or a
Hilbert--Polya realization.

It is separate from the PRD v2 Lean project. Nothing in PRD v2 is imported,
rewritten, or required by this repository.

## Pinned environment

- Lean 4.36.0
- Mathlib tag v4.36.0
- integrated Lean project release: `v1.0.0`
- development branch: `lean-4.36-strict-verification`

## Verification levels

```text
lake build
python scripts/strict_verify.py --local-preflight
python scripts/strict_verify.py --local-preflight --with-numerics
python scripts/strict_verify.py --local-preflight --require-full
python scripts/strict_verify.py
```

The last command is strict. It fails unless Comparator and the bundled
nanoda, con-leche, and lean4lean stages all run successfully. Strict mode is
intended for Linux with bubblewrap; GitHub Actions provides that environment.
The Windows local preflight recompiles and replays `Solution.lean` through
Lean's kernel, but explicitly does not make an independent-kernel claim.

`Challenge.lean` is the only file allowed to contain specification holes.
`Solution.lean` must prove the same named declarations. The complete axiom
allowlist is exactly `propext`, `Quot.sound`, and `Classical.choice`.
Any other axiom reported by `#print axioms` fails verification.

The companion reproduction archive is `../reproduction`.  Its manifest
separates certified computation, finite checks, numerical reproduction, and
exploratory simulation.  `strict_verify.py` always audits its coverage and
hashes; `--with-numerics` additionally runs the portable smoke profile in a
temporary copy so stored results are not overwritten.

See `paper_theorem_inventory.json` for all theorem-like environments in the current manuscript and `PAPER_LEAN_MAP.md` for the exact formalized scope.

`--require-full` is the publication-completion gate. It succeeds only when
every theorem-like manuscript item has a stable label, status `proved`, and
at least one checked Lean declaration. The current generated receipt is
`report/generated/full-formalization.json`; it intentionally remains failing
until the entire manuscript, rather than only its verified kernels and exact
conditional interfaces, has been formalized.

The public Git remote, Zenodo deposit, and arXiv submission are reserved for
one coordinated release after technical completion. The repository is already
locally separate, but has no remote yet. See `PUBLIC_RELEASE_CHECKLIST.md` for
the final release sequence; the manuscript's Git URL and Zenodo DOI are added
after those identifiers exist.

## License

The Lean sources and scripts are released under the MIT License (see `LICENSE`).
Generated reports and numerical data are released under CC BY 4.0.
