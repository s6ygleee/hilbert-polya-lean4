"""Check full-residual identities and the interval congruence boundary."""

import sys
import unittest
from pathlib import Path

import mpmath as mp
from flint import arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_nested_residual import block, full_residual_gram, triangular_test
from audit_finite_schur import negative_ldl_witness, positive_ldl


class ResidualTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512
        mp.mp.dps = 120

    def test_full_gram_keeps_cross_terms(self):
        outer_action = arb_mat([[1, 2, 3, 4], [-1, 0, 2, 1], [2, 3, -1, 1]])
        coupling = arb_mat([[1, 2], [3, 4]])
        complement = arb_mat([[4, 1], [1, 3]])
        candidate = arb_mat([[1, -1], [0, 1]])
        gram = outer_action.transpose() * outer_action
        actual = full_residual_gram(gram, coupling, complement, candidate)
        inner = coupling - complement * candidate
        outer = block(outer_action, 0, 3, 0, 2) - block(outer_action, 0, 3, 2, 4) * candidate
        self.assertEqual(actual, inner.transpose() * inner + outer.transpose() * outer)
        incomplete = arb_mat(gram)
        for row in range(2):
            for column in range(2, 4):
                incomplete[row, column] = 0
                incomplete[column, row] = 0
        self.assertNotEqual(full_residual_gram(incomplete, coupling, complement, candidate), actual)

    def test_positive_congruence_replay(self):
        matrix = arb_mat([[3, 1], [1, 2]])
        result, transform = triangular_test(matrix)
        self.assertEqual(result['status'], 'PASS')
        replay, _ = triangular_test(matrix, transform)
        self.assertEqual(replay['status'], 'PASS')

    def test_negative_surrogate_is_not_operator_counterexample(self):
        result, _ = triangular_test(arb_mat([[1, 2], [2, 1]]))
        self.assertEqual(result['status'], 'NEGATIVE_SURROGATE')
        self.assertFalse(result['actual_operator_counterexample'])

    def test_bad_transform_rejected(self):
        with self.assertRaises(ValueError):
            triangular_test(arb_mat([[3, 1], [1, 2]]), [['1', '0'], ['1', '1']])

    def test_fixed_envelope_can_fail_for_positive_actual_matrix(self):
        actual = arb_mat([['0.1', 0, 1], [0, 2, 0], [1, 0, 100]])
        self.assertTrue(positive_ldl(actual) > 0)
        outer_action = arb_mat([[1, 0]])
        finite = block(actual, 0, 2, 0, 2)
        comparison = finite - outer_action.transpose() * outer_action
        self.assertTrue(comparison[0, 0] < 0)
        improved = finite - outer_action.transpose() * outer_action / 100
        self.assertTrue(positive_ldl(improved) > 0)

    def test_solver_free_negative_witness(self):
        entries, value, pivot = negative_ldl_witness(arb_mat([[1, 2], [2, 1]]))
        self.assertEqual(len(entries), 2)
        self.assertEqual(pivot, 1)
        self.assertTrue(value < 0)
        with self.assertRaises(ValueError):
            negative_ldl_witness(arb_mat([[2, 1], [1, 2]]))

    def test_failed_congruence_does_not_report_false_eigen_lower(self):
        result, _ = triangular_test(arb_mat([[1, 2], [2, 1]]), [['2', '0'], ['0', '1']])
        self.assertEqual(result['status'], 'INCONCLUSIVE')
        self.assertIsNone(result['lower_bound'])


if __name__ == '__main__':
    unittest.main()
