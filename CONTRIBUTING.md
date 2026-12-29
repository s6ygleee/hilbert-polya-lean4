# Contributing to hilbert-polya-lean4

Reproductions, error reports, counterexamples and new formal proofs are all welcome. A failed
run reported with its log is a valid result. The project overview, open problems and starter
tasks are at https://www.levakuda.com/torus-node/for-researchers.html.

## Start here

- Starter tasks with time estimates: https://github.com/s6ygleee/hilbert-polya-lean4/issues?q=is%3Aopen+label%3A%22good+first+issue%22
- To take a task, comment "I'll take this" on the issue; it is then labelled `claimed`. If a claimed
  task has no update for 14 days, it is reopened for others.
- Questions: https://github.com/s6ygleee/torus-node/discussions

## Build and check

```text
cd lean && lake exe cache get && lake build WindowWeil AxiomAudit && python scripts/check_axioms.py
cd lean_bounds && lake exe cache get && lake build && lake env lean AxiomAudit.lean
```

Numerics: `reproduction/README.md` (Theorem A, about 5 minutes) and
`certificate_log3/README.md` (Theorem B). `lean/paper_lean_map.json` states the status of every
paper item. The project is a partial formalization and does not prove the Riemann hypothesis.

## Reports

Use the issue forms: **Reproduction report** (pass or fail) or **Error or gap**. Always give the
commit or tag, the toolchain, your OS and the full log.

## Pull requests

- Do not weaken a statement, add an assumption or change a definition to make a proof pass;
  propose a changed statement as a new item.
- No `sorry`, `admit` or new axioms. The axiom audit must admit only `propext`, `Quot.sound` and
  `Classical.choice`.
- Say which paper item the change concerns, using `lean/paper_lean_map.json`.
- A passing build is necessary but not sufficient; the maintainer also checks that the Lean
  statement matches the paper statement.

## Credit

Every report, including a failed reproduction, is acknowledged by name or GitHub handle in the
next release notes unless you ask otherwise. Contributions that change a result are acknowledged
in the next version of the paper (https://doi.org/10.5281/zenodo.24651294); a substantial part of a new result leads to an offer of
co-authorship, agreed with the contributor. Details: https://www.levakuda.com/torus-node/for-researchers.html#credit

## License

Contributions are accepted under the repository's licenses (code MIT; data and text CC BY 4.0).
