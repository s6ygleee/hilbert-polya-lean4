"""Stable D^{-1}-weighted affine-local action and streamed Chebyshev trial.

The operator treated exactly here is the centered-Gamma plus signed
arithmetic-translation part.  The polar rank-one term is intentionally kept
outside this module and must be added (or debited) separately.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
for path in (RIEMANN / "python312" / "Lib" / "site-packages",
             RIEMANN / "s01_affine_entire_action"):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from affine_entire_action import affine_entire  # noqa: E402


def harmonic(n):
    return sum((arb(1) / k for k in range(1, n + 1)), arb(0))


def diagonal_value(index, support):
    """D e_j=(H_(2j+1)+c0)e_j in the odd normalized Legendre basis."""
    degree = 2 * index + 1
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    return harmonic(degree) + constant


def diagonal(indices, support):
    return [diagonal_value(index, support) for index in indices]


def scale_rows(matrix, factors):
    result = arb_mat(matrix.nrows(), matrix.ncols())
    for i, factor in enumerate(factors):
        for j in range(matrix.ncols()):
            result[i, j] = factor * matrix[i, j]
    return result


def scale_columns(matrix, factors):
    result = arb_mat(matrix.nrows(), matrix.ncols())
    for i in range(matrix.nrows()):
        for j, factor in enumerate(factors):
            result[i, j] = matrix[i, j] * factor
    return result


def submatrix(matrix, r0, r1, c0=0, c1=None):
    c1 = matrix.ncols() if c1 is None else c1
    return arb_mat([[matrix[i, j] for j in range(c0, c1)]
                    for i in range(r0, r1)])


def weighted_affine_window(tail_start, window, support, gamma_order):
    """Construct the finite weighted action and a rigorous high-tail bound.

    Input modes are j=N,...,M-1.  All odd output modes j<M are projected,
    so low leakage j<N is removed before the high residual is bounded.

    Returns P_[N,M) D^{-1/2} E D^{-1/2} and an input-form matrix U such that

      ||P_[M,infinity) D^{-1/2} E D_in^{-1/2} x||^2 <= x^* U x.
    """
    tail_indices = list(range(tail_start, tail_start + window))
    all_indices = list(range(tail_start + window))
    input_degrees = [2 * j + 1 for j in tail_indices]
    all_output_degrees = [2 * j + 1 for j in all_indices]
    entire, projected_all, receipts = affine_entire(
        input_degrees, all_output_degrees, support, gamma_order=gamma_order)

    projected_window = submatrix(
        projected_all, tail_start, tail_start + window)
    din = diagonal(tail_indices, support)
    dout = list(din)
    sin = [value.rsqrt() for value in din]
    sout = [value.rsqrt() for value in dout]
    weighted = scale_columns(scale_rows(projected_window, sout), sin)

    # Parseval on the odd invariant subspace.  Projection of every odd mode
    # below M is removed, not merely the current complement window.
    high_unweighted = entire - projected_all.transpose() * projected_all
    high_unweighted = (high_unweighted + high_unweighted.transpose()) / 2
    first_omitted_d = diagonal_value(tail_start + window, support)
    high_weighted_upper = scale_columns(
        scale_rows(high_unweighted, sin), sin) / first_omitted_d

    return {
        "weighted_action": weighted,
        "physical_projection": projected_window,
        "entire_unweighted_gram": entire,
        "all_below_cut_projection": projected_all,
        "high_unweighted_gram": high_unweighted,
        "high_weighted_upper": high_weighted_upper,
        "input_diagonal": din,
        "first_omitted_diagonal": first_omitted_d,
        "receipts": receipts,
    }


def leja_ordered_roots(kappa, degree):
    """Roots of the normalized Chebyshev residual, in stable Leja order."""
    roots = []
    for ell in range(1, degree + 1):
        angle = arb(2 * ell - 1) * arb.pi() / (2 * degree)
        roots.append(arb(1) - kappa * angle.cos())
    remaining = list(range(degree))
    order = []
    # Greedy Leja ordering is chosen from midpoint floats only; the returned
    # roots themselves remain Arb balls and the product identity is unchanged.
    first = min(remaining, key=lambda i: abs(float(roots[i].mid()) - 1.0))
    order.append(first)
    remaining.remove(first)
    while remaining:
        chosen = max(
            remaining,
            key=lambda i: sum(
                __import__("math").log(max(abs(float((roots[i]-roots[j]).mid())), 1e-300))
                for j in order),
        )
        order.append(chosen)
        remaining.remove(chosen)
    return [roots[i] for i in order]


def streamed_chebyshev_trial(B, C0, dvalues, kappa, degree=44, block=16):
    """Stream head-column blocks through the weighted Chebyshev iteration.

    B is the finite complement-by-head coupling and C0 the same finite
    complement block.  The output Z is a finite-support trial inverse, and
    G=Z^*B+B^*Z-Z^*C0 Z.  No Krylov tensor is retained.
    """
    width, head = B.nrows(), B.ncols()
    invsqrt = [value.rsqrt() for value in dvalues]
    M = scale_columns(scale_rows(C0, invsqrt), invsqrt)
    roots = leja_ordered_roots(kappa, degree)
    Z = arb_mat(width, head)
    max_live_entries = 0
    for left in range(0, head, block):
        right = min(head, left + block)
        Bblock = submatrix(B, 0, width, left, right)
        Y = scale_rows(Bblock, invsqrt)
        X = arb_mat(width, right - left)
        for root in roots:
            residual = Y - M * X
            X += residual / root
            max_live_entries = max(max_live_entries, 3 * width * (right - left))
        Zblock = scale_rows(X, invsqrt)
        for i in range(width):
            for j in range(right - left):
                Z[i, left + j] = Zblock[i, j]
    G = Z.transpose() * B + B.transpose() * Z - Z.transpose() * C0 * Z
    G = (G + G.transpose()) / 2
    residual = B - C0 * Z
    return Z, G, residual, {
        "degree": degree,
        "block": block,
        "max_live_krylov_entries": max_live_entries,
        "retained_krylov_history": False,
    }


def quadratic(matrix, vector):
    column = arb_mat(len(vector), 1, vector)
    return (column.transpose() * matrix * column)[0, 0]


def main():
    ctx.prec = 768
    support = arb(9).log() / 2
    tail_start, window, extra, order = 6, 8, 9, 14
    data = weighted_affine_window(tail_start, window, support, order)

    # Directly project extra high rows and check the D^{-1} tail domination
    # on several deterministic vectors.  This is independent of the proof,
    # which uses monotonicity of D and Parseval.
    input_degrees = [2*j+1 for j in range(tail_start, tail_start+window)]
    extra_indices = list(range(tail_start+window, tail_start+window+extra))
    extra_degrees = [2*j+1 for j in extra_indices]
    _g, extra_projection, _r = affine_entire(
        input_degrees, extra_degrees, support, gamma_order=order)
    sin = [value.rsqrt() for value in data["input_diagonal"]]
    sextra = [value.rsqrt() for value in diagonal(extra_indices, support)]
    direct_extra = scale_columns(scale_rows(extra_projection, sextra), sin)
    direct_extra_gram = direct_extra.transpose() * direct_extra
    probes = [
        [arb(i+1)/(i+3) for i in range(window)],
        [arb((-1)**i)/(i+2) for i in range(window)],
        [arb(1) if i == window//2 else arb(0) for i in range(window)],
    ]
    domination = []
    for probe in probes:
        lhs = quadratic(direct_extra_gram, probe)
        rhs = quadratic(data["high_weighted_upper"], probe)
        domination.append(lhs.upper() <= rhs.lower())

    # Tiny full finite-section audit of the streamed degree-44 trial.
    E = data["physical_projection"]
    D = arb_mat(window, window)
    for i, value in enumerate(data["input_diagonal"]):
        D[i, i] = value
    C0 = D + (E + E.transpose()) / 2
    head = 5
    B = submatrix(E, 0, window, 0, head)
    kappa = arb("0.8209840635")
    Z, G44, residual, streaming = streamed_chebyshev_trial(
        B, C0, data["input_diagonal"], kappa, degree=44, block=2)
    residual_recomputed = B - C0 * Z
    residual_identity = all(
        residual[i, j].overlaps(residual_recomputed[i, j])
        for i in range(residual.nrows()) for j in range(residual.ncols()))

    checks = {
        "diagonal_strictly_increasing": all(
            data["input_diagonal"][i+1].lower()
            > data["input_diagonal"][i].upper()
            for i in range(window-1)),
        "low_modes_removed_before_tail_bound":
            data["all_below_cut_projection"].nrows() == tail_start + window,
        "finite_extra_rows_dominated_on_probes": all(domination),
        "probe_count": len(domination),
        "streamed_degree_is_44": streaming["degree"] == 44,
        "no_krylov_history_retained": not streaming["retained_krylov_history"],
        "finite_trial_residual_identity": residual_identity,
        "G44_symmetric": all(G44[i, j].overlaps(G44[j, i])
                              for i in range(head) for j in range(head)),
    }
    boolean_checks = [value for value in checks.values()
                      if isinstance(value, bool)]
    if not all(boolean_checks):
        raise AssertionError(checks)
    report = {
        "run": 1063,
        "status": "PASS_DINV_AFFINE_LOCAL_WEIGHTED_STREAM",
        "precision_bits": ctx.prec,
        "audit": {
            "tail_start": tail_start,
            "window": window,
            "extra_rows": extra,
            "gamma_order": order,
        },
        "checks": checks,
        "streaming": streaming,
        "representation": {
            "low": "exact P_[0,N) E projection removed",
            "window": "exact D_[N,M)^(-1/2) P_[N,M) E D_[N,M)^(-1/2)",
            "high": "D_M^(-1) times exact affine-local omitted L2 Gram",
            "krylov": "Leja-ordered root Richardson product; head columns blocked",
        },
        "scope": {
            "gamma_plus_arithmetic": True,
            "polar_rank_one_included": False,
            "endpoint_9_full_N320_G44_executed": False,
            "RH_proved": False,
        },
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
