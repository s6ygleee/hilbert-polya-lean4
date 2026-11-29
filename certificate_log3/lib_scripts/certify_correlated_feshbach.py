"""Pay the scalar tail debit once, then eliminate finite blocks with all correlations."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import identity, load_symmetric, positive_ldl
from certify_nested_residual import block, triangular_test


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--head-size', type=int, default=60)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    ctx.prec = 768
    mp.mp.dps = 130
    certificate = json.loads((args.directory / 'schur_certificate.json').read_text(encoding='utf-8'))
    for name, key in (('head.txt', 'head_sha256'), ('infinite_gram.txt', 'gram_sha256')):
        if hashlib.sha256((args.directory / name).read_bytes()).hexdigest() != certificate[key]:
            raise ValueError('Input provenance mismatch')
    head = load_symmetric(args.directory / 'head.txt')
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    dimension = head.nrows()
    cutoff = args.head_size
    if not 0 < cutoff < dimension:
        raise ValueError('Proper head split required')
    beta = arb(certificate['beta_shifted_model']).lower()
    error = arb(certificate['whole_operator_error']).upper()
    if not beta > 0:
        raise ValueError('Positive outer complement bound required')
    effective = head - error * identity(dimension) - gram / beta
    low = block(effective, 0, cutoff, 0, cutoff)
    coupling = block(effective, cutoff, dimension, 0, cutoff)
    complement = block(effective, cutoff, dimension, cutoff, dimension)
    pivot = positive_ldl(complement)
    reduced = low - coupling.transpose() * complement.inv() * coupling
    reduced = (reduced + reduced.transpose()) / 2
    transform_path = args.output.with_suffix('.transform.json')
    saved = json.loads(transform_path.read_text(encoding='utf-8')) if args.replay else None
    result, transform = triangular_test(reduced, saved)
    if transform is not None and not args.replay:
        transform_path.write_text(json.dumps(transform) + '\n', encoding='utf-8')
    result.update(scope='Full analytic form at the stated radius, by one outer debit and exact finite elimination',
                  radius=certificate.get('radius_specification', 'log(7)/2'),
                  outer_dimension=dimension, final_head_size=cutoff,
                  finite_complement_LDL_pivot=str(pivot), beta_outer=str(beta),
                  whole_operator_error=str(error), all_cross_gram_blocks_retained=True,
                  replay_without_numerical_solver=args.replay,
                  PASS_full_form=bool(result['status'] == 'PASS'), all_radii=False,
                  head_sha256=certificate['head_sha256'], gram_sha256=certificate['gram_sha256'])
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
