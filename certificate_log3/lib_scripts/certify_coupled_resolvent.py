"""Coupled infinite-tail inverse envelopes at certified positive shifts."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_anisotropic_outer import discrepancy
from audit_finite_schur import identity, load_symmetric
from certify_nested_residual import block, triangular_test
from certify_weighted_tail_bridge import upper_witness
from exact_action_gram import ball, harmonic


def coupled_envelopes(tail, coupling, gram_head, gram_cross, gram_tail, beta):
    if not beta > 0:
        raise ValueError('Positive outer lower bound required')
    candidate = tail.inv() * coupling
    lower = coupling.transpose() * candidate
    corrected = tail - gram_tail / beta
    residual = (gram_head - gram_cross.transpose() * candidate
                - candidate.transpose() * gram_cross
                + candidate.transpose() * gram_tail * candidate)
    residual_cross = gram_cross - gram_tail * candidate
    upper = (lower + residual / beta
             + residual_cross.transpose() * corrected.inv() * residual_cross / beta**2)
    direct_coupling = coupling - gram_cross / beta
    direct = gram_head / beta + direct_coupling.transpose() * corrected.inv() * direct_coupling
    return lower, upper, direct, corrected


def perturbation_budget(error, coupling_norm, inverse_lower):
    if not error >= 0 or not coupling_norm >= 0 or not inverse_lower > 0:
        raise ValueError('Invalid two-sided model transfer budget')
    difference = 2 * error
    return (difference * coupling_norm**2 / inverse_lower**2
            + (2 * coupling_norm * difference + difference**2) / inverse_lower).upper()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('envelope', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--head-size', type=int, default=12)
    parser.add_argument('--shifts', type=int, nargs='+', default=[16, 12, 11])
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    report_path = args.directory / 'report.json'
    report = json.loads(report_path.read_text(encoding='utf-8'))
    envelope = json.loads(args.envelope.read_text(encoding='utf-8'))
    ctx.prec = max(1024, report['precision'])
    mp.mp.dps = 140
    if report['radius_specification'] != envelope['radius_specification']:
        raise ValueError('Envelope radius mismatch')
    dimension, cutoff = report['dimension'], args.head_size
    tail_size = dimension - cutoff
    if not 0 < cutoff < dimension or report.get('polar_projection_dimension', dimension) > dimension:
        raise ValueError('Need a proper split with contained polar model')
    if any(shift < 0 for shift in args.shifts) or len(set(args.shifts)) != len(args.shifts):
        raise ValueError('Use distinct nonnegative shifts')
    for name in ('head', 'infinite_gram'):
        if hashlib.sha256((args.directory / f'{name}.txt').read_bytes()).hexdigest() != report['sha256'][name]:
            raise ValueError('Producer input hash mismatch')
    args.output.mkdir(parents=True, exist_ok=True)
    summary_path = args.output / 'certificate.json'
    parent_hashes = {'producer': hashlib.sha256(report_path.read_bytes()).hexdigest(),
                     'envelope': hashlib.sha256(args.envelope.read_bytes()).hexdigest()}
    saved = json.loads(summary_path.read_text(encoding='utf-8')) if args.replay else None
    if saved and (saved['parent_hashes'] != parent_hashes or saved['head_size'] != cutoff
                  or saved['shifts'] != args.shifts):
        raise ValueError('Replay provenance changed')
    error = arb(report['total_operator_error']).upper()
    head = load_symmetric(args.directory / 'head.txt') - error * identity(dimension)
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    tail = block(head, cutoff, dimension, cutoff, dimension)
    coupling = block(head, cutoff, dimension, 0, cutoff)
    gram_head = block(gram, 0, cutoff, 0, cutoff)
    gram_cross = block(gram, cutoff, dimension, 0, cutoff)
    gram_tail = block(gram, cutoff, dimension, cutoff, dimension)
    support = arb(report['radius_specification'])
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    arithmetic_bound = envelope.get('arithmetic_degree_upper', report['arithmetic_degree_upper'])
    base_beta = (ball(harmonic(2 * dimension + 1)) + constant - arb(envelope['gamma_odd_norm_upper'])
                 - arb(arithmetic_bound) - 2 * error).lower()
    trace_tail = sum((gram_tail[index, index] for index in range(tail_size)), arb(0))
    total_coupling = coupling.transpose() * coupling + gram_head
    coupling_norm = sum((total_coupling[index, index] for index in range(cutoff)), arb(0)).upper().sqrt()
    records = []
    for shift in args.shifts:
        beta = (base_beta + shift).lower()
        if not beta > 0:
            records.append({'shift': shift, 'status': 'OUTER_LOWER_NOT_POSITIVE', 'beta': str(beta),
                            'actual_operator_counterexample': False})
            continue
        shifted_tail = tail + shift * identity(tail_size)
        transform_path = args.output / f'shift_{shift}_transform.json'
        corrected = shifted_tail - gram_tail / beta
        old_record = next((record for record in saved['records'] if record['shift'] == shift), None) if saved else None
        if old_record and old_record['status'] != 'PASS_SHIFTED_INFINITE_RESOLVENT':
            witness = old_record['negative_comparison_witness']
            direction = arb_mat(tail_size, 1, [arb(value) for value in witness['entries']])
            if not (direction.transpose() * corrected * direction)[0, 0] < 0:
                raise AssertionError('Negative comparison replay failed')
            records.append(old_record)
            continue
        transform = json.loads(transform_path.read_text(encoding='utf-8')) if saved else None
        check, transform = triangular_test(corrected, transform)
        if transform is not None and not saved:
            transform_path.write_text(json.dumps(transform) + '\n', encoding='utf-8')
        record = {'shift': shift, 'beta': str(beta), 'corrected_tail_check': check}
        if check['status'] != 'PASS':
            record.update(status='COUPLED_COMPARISON_NOT_CERTIFIED', actual_operator_counterexample=False)
            record['negative_comparison_witness'] = upper_witness(corrected)
            records.append(record)
            continue
        lower, upper, direct, _ = coupled_envelopes(shifted_tail, coupling, gram_head,
                                                   gram_cross, gram_tail, beta)
        delta = (min(arb(check['lower_bound']).lower(), beta)
                 / (1 + trace_tail.upper().sqrt() / beta)**2).lower()
        if not delta > 0:
            raise ValueError('No positive full-tail coercivity')
        transfer = perturbation_budget(error, coupling_norm, delta)
        identity_error = discrepancy(upper - direct)
        if not identity_error < arb('1e-100'):
            raise AssertionError('Coupled inverse formulas disagree')
        actual_lower = lower - transfer * identity(cutoff)
        actual_upper = upper + transfer * identity(cutoff)
        files = {}
        for name, matrix in (('model_lower', lower), ('model_upper', upper),
                             ('actual_lower', actual_lower), ('actual_upper', actual_upper)):
            path = args.output / f'shift_{shift}_{name}.txt'
            path.write_text(str(matrix) + '\n', encoding='ascii')
            files[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        record.update(status='PASS_SHIFTED_INFINITE_RESOLVENT',
                      full_tail_coercivity_lower=str(delta), model_to_actual_norm_error=str(transfer),
                      exact_coupled_identity_discrepancy=str(identity_error),
                      actual_coupling_inverse_norm_upper=str(discrepancy(actual_upper)),
                      loewner_band_width_norm_upper=str(discrepancy(actual_upper - actual_lower)),
                      output_matrix_hashes=files,
                      unshifted_neumann_sufficient_test=bool(arb(shift) / delta < 1))
        records.append(record)
    result = {'scope': 'Loewner envelopes for C_A*(R_A+lambda I)^(-1)C_A on the stated tail',
              'radius': report['radius_specification'], 'head_size': cutoff, 'dimension': dimension,
              'shifts': args.shifts,
              'matrix_bounds_are_not_entrywise_intervals': True,
              'parent_hashes': parent_hashes, 'records': records,
              'zero_shift_certified': any(record['shift'] == 0 and record['status'] == 'PASS_SHIFTED_INFINITE_RESOLVENT'
                                          for record in records),
              'zero_shift_attempted': 0 in args.shifts,
              'all_radii_positive': False, 'replay_without_numerical_solver': args.replay}
    summary_path.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
