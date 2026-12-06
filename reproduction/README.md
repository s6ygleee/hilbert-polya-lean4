# Numerical reproduction

Python 3.12 with `mpmath`; the interval certificates also need `python-flint` (Arb).
Scripts whose values are quoted in the paper write a JSON file next to themselves; the
remaining scripts are checks that print their result (for example `orbit_check.py`,
`counting_check.py`) or helpers imported by other scripts (`qw_fast.py`).
See the appendix "Numerical reproduction" of the paper for the list of results and
evidence classes.

Theorem A (about 5 minutes; the second command reads the file written by the first):

    python R1_arb.py 3 3.5 4 4.5 5 5.5 6 6.5 7 7.5 8 9 10 11 12 > R1_check_grid.jsonl
    python R1_analytic.py 1 0.448 0.22 13      # lambda(L) <= exp(-0.22 L e^L)
    python R1_analytic.py 1.1 0.47 0.15 13     # lambda(L) <= exp(-0.15 L e^{1.1L})

Every row must report "ok": true. Other examples:

    python thm85_interval.py
    python window_width.py 11 12 50
    python window_consistency.py 4 12 40 150
    python string_density.py 40 12 1.5,2,2.5
    python width_parameters.py 300
    python resonant_head/certify_resonant_measure.py

`qw_fast.py` assembles the Galerkin matrices of the window form and is imported by the
window scripts.

## License

Scripts: MIT License (see `LICENSE`). Numerical results (JSON, DAT): CC BY 4.0.
## Added 2026-12-01 (manuscript v2)
- `l1_smooth.py`: Proposition prop:L1 (limit-free norm), both sides of (L1).
- `strip_gram.py`, `width_test.py`: Proposition prop:stripgram (strip Gram, b-dependence, |zeta| running minima).
- `t1_t2.py`: heat trace from zeros vs from pole + Gamma + prime orbits; Hankel test.
- `t2_discriminate.py`: Hankel test with one zero moved off the line.
- `zeros300.json`: first 300 positive ordinates used by these scripts.
## Added in release v1.1.1
- `outside_energy_check.py`: the outside-energy inequality of Remark rem:everywindow against the prolate defect.
- `everywindow_T1.py`: the least admissible log log T_1 for the every-window lower bound of Remark rem:everywindow.
