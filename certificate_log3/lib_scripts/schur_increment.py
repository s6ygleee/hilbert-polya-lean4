"""Exact correlated decrement when one finite tail block is added."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import identity, load_symmetric, positive_ldl
from certify_nested_residual import block, triangular_test


def finite_schur(matrix, head_size, cutoff):
    if not 0 < head_size < cutoff <= matrix.nrows() or matrix.nrows() != matrix.ncols():
        raise ValueError('Invalid finite section')
    low = block(matrix, 0, head_size, 0, head_size)
    coupling = block(matrix, head_size, cutoff, 0, head_size)
    tail = block(matrix, head_size, cutoff, head_size, cutoff)
    positive_ldl(tail)
    return low - coupling.transpose() * tail.inv() * coupling


def schur_increment(matrix, head_size, cutoff, extended):
    if not 0 < head_size < cutoff < extended <= matrix.nrows() or matrix.nrows() != matrix.ncols():
        raise ValueError('Invalid nested finite sections')
    tail = block(matrix, head_size, cutoff, head_size, cutoff)
    coupling = block(matrix, head_size, cutoff, 0, head_size)
    added = block(matrix, cutoff, extended, cutoff, extended)
    bridge = block(matrix, head_size, cutoff, cutoff, extended)
    new_coupling = block(matrix, cutoff, extended, 0, head_size)
    positive_ldl(tail)
    inverse = tail.inv()
    pivot = added - bridge.transpose() * inverse * bridge
    pivot_lower = positive_ldl(pivot)
    residual = new_coupling - bridge.transpose() * inverse * coupling
    decrement = residual.transpose() * pivot.inv() * residual
    return decrement, pivot_lower


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('matrix', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--head-size', type=int, default=60)
    parser.add_argument('--cutoffs', type=int, nargs='+', default=[100, 130, 165])
    parser.add_argument('--relative-budget', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--diagonal-shift', default='0')
    args = parser.parse_args()
    if args.replay and not args.relative_budget:
        raise ValueError('Replay requires a saved relative-budget transform')
    ctx.prec = 768
    mp.mp.dps = 130
    matrix = load_symmetric(args.matrix)
    shift = arb(args.diagonal_shift).upper()
    if not shift >= 0 or not shift.is_finite():
        raise ValueError('Nonnegative finite model shift required')
    matrix -= shift * identity(matrix.nrows())
    if len(args.cutoffs) < 2 or any(left >= right for left, right in zip(args.cutoffs, args.cutoffs[1:])):
        raise ValueError('Increasing cutoffs required')
    reports = []
    transform, margin = None, None
    total_budget = arb(0)
    if args.relative_budget:
        reference = finite_schur(matrix, args.head_size, args.cutoffs[0])
        transform_path = args.output.with_suffix('.transform.json')
        saved = json.loads(transform_path.read_text(encoding='utf-8')) if args.replay else None
        certificate, entries = triangular_test(reference, saved)
        if certificate['status'] != 'PASS':
            raise ValueError('No positive reference metric')
        if not args.replay:
            transform_path.write_text(json.dumps(entries) + '\n', encoding='utf-8')
        transform = arb_mat([[arb(value) for value in row] for row in entries])
        margin = arb(certificate['congruence_margin']).lower()
    for cutoff, extended in zip(args.cutoffs, args.cutoffs[1:]):
        decrement, pivot = schur_increment(matrix, args.head_size, cutoff, extended)
        old_schur = finite_schur(matrix, args.head_size, cutoff)
        difference = old_schur - finite_schur(matrix, args.head_size, extended)
        error = difference - decrement
        overlap = sum(difference[row, column].overlaps(decrement[row, column])
                      for row in range(args.head_size) for column in range(args.head_size))
        if overlap != args.head_size**2:
            raise AssertionError('Finite decrement identities disagree')
        norm = max(sum((abs(error[row, column]).upper() for column in range(args.head_size)), arb(0)).upper()
                   for row in range(args.head_size))
        trace_upper = sum((decrement[index, index] for index in range(args.head_size)), arb(0)).upper()
        if not trace_upper >= 0:
            raise AssertionError('Invalid positive decrement trace')
        failed_scalar = next((index for index in range(args.head_size)
                              if old_schur[index, index] - trace_upper < 0), None)
        reports.append({'cutoff': cutoff, 'extended': extended, 'identity_overlaps': overlap,
                        'identity_error_norm_upper': str(norm), 'added_tail_LDL_pivot': str(pivot),
                        'decrement_operator_norm_upper_by_trace': str(trace_upper),
                        'scalar_trace_surrogate_negative_coordinate': failed_scalar,
                        'scalar_trace_surrogate_value': None if failed_scalar is None else
                            str(old_schur[failed_scalar, failed_scalar] - trace_upper),
                        'scalar_failure_is_actual_counterexample': False,
                        'PSD_decrement': 'algebraic E* F^-1 E with verified F>0'})
        if transform is not None:
            normalized = transform.transpose() * decrement * transform
            relative_trace = sum((normalized[index, index] for index in range(args.head_size)), arb(0)).upper()
            relative_rows = max(sum((abs(normalized[row, column]).upper() for column in range(args.head_size)), arb(0)).upper()
                                for row in range(args.head_size))
            relative_bound = (min(relative_trace, relative_rows) / margin).upper()
            if not relative_bound >= 0:
                raise AssertionError('Invalid relative PSD bound')
            total_budget += relative_bound
            reports[-1]['relative_budget_upper'] = str(relative_bound)
    result = {'scope': 'Finite-section decrement identities only; no infinite or all-radius budget',
              'matrix_sha256': hashlib.sha256(args.matrix.read_bytes()).hexdigest(),
              'diagonal_shift': str(shift),
              'head_size': args.head_size, 'transitions': reports,
              'uniform_budget_proved': False, 'all_radii': False}
    if transform is not None:
        result.update(relative_budget_total_upper=str(total_budget.upper()),
                      finite_relative_budget_PASS=bool(total_budget < 1),
                      relative_budget_metric='S at first listed cutoff; one common metric for all increments',
                      replay_without_numerical_solver=args.replay)
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
