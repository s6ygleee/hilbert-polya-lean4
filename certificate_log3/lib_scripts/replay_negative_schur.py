"""Generate or replay an interval negative witness for a SUFFICIENT surrogate."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import load_symmetric, negative_ldl_witness


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('matrix', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    ctx.prec = 768
    matrix = load_symmetric(args.matrix)
    digest = hashlib.sha256(args.matrix.read_bytes()).hexdigest()
    if args.replay:
        record = json.loads(args.output.read_text(encoding='utf-8'))
        if record['matrix_sha256'] != digest:
            raise ValueError('Surrogate matrix hash changed')
        entries = record['witness_entries']
        pivot = record['negative_pivot_index']
    else:
        entries, _, pivot = negative_ldl_witness(matrix)
    if len(entries) != matrix.nrows():
        raise ValueError('Invalid witness size')
    direction = arb_mat(matrix.nrows(), 1, [arb(value) for value in entries])
    value = (direction.transpose() * matrix * direction)[0, 0]
    norm = (direction.transpose() * direction)[0, 0]
    if not value < 0 or not norm > 0:
        raise ValueError('Negative witness failed replay')
    record = {'status': 'CERTIFIED_NEGATIVE_SURROGATE', 'matrix_sha256': digest,
              'negative_pivot_index': pivot, 'witness_entries': entries,
              'quadratic_interval': str(value), 'normalized_rayleigh_interval': str(value / norm),
              'actual_operator_counterexample': False, 'uses_eigensolver': False,
              'replayed': args.replay}
    args.output.write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({name: value for name, value in record.items() if name != 'witness_entries'}, indent=2))


if __name__ == '__main__':
    main()
