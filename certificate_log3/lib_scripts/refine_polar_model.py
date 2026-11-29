"""Change a contained polar projection without regenerating the outer Gram."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_finite_schur import load_symmetric
from exact_action_gram import basis
from split_action_gram import fixed_polar_data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--projection', type=int, required=True)
    args = parser.parse_args()
    source_report = args.source / 'report.json'
    report = json.loads(source_report.read_text(encoding='utf-8'))
    ctx.prec = report['precision']
    dimension = report['dimension']
    old_dimension = report['polar_projection_dimension']
    if not old_dimension < args.projection <= dimension:
        raise ValueError('Refinement must remain in the produced finite section')
    for name in ('head', 'infinite_gram'):
        if hashlib.sha256((args.source / f'{name}.txt').read_bytes()).hexdigest() != report['sha256'][name]:
            raise ValueError('Parent input hash mismatch')
    support = arb(report['radius_specification'])
    _, coefficients = basis(dimension)
    old_vector, _ = fixed_polar_data(coefficients, support, old_dimension)
    new_vector, new_error = fixed_polar_data(coefficients, support, args.projection)
    head = load_symmetric(args.source / 'head.txt')
    head -= 2 * support * (new_vector * new_vector.transpose() - old_vector * old_vector.transpose())
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'head.txt').write_text(str(head) + '\n', encoding='ascii')
    (args.output / 'infinite_gram.txt').write_bytes((args.source / 'infinite_gram.txt').read_bytes())
    report.update(polar_projection_dimension=args.projection,
                  polar_operator_error=str(new_error),
                  total_operator_error=str((arb(report['gamma_operator_error']) + new_error).upper()),
                  parent_report_sha256=hashlib.sha256(source_report.read_bytes()).hexdigest(),
                  transformation='Exact finite rank-one update; Q_N polar action remains zero',
                  elapsed_seconds=None, effective_positivity='NOT_YET_TESTED')
    report['sha256'] = {name: hashlib.sha256((args.output / f'{name}.txt').read_bytes()).hexdigest()
                        for name in ('head', 'infinite_gram')}
    (args.output / 'report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('Contained polar refinement complete; unchanged entire outer Gram', flush=True)


if __name__ == '__main__':
    main()
