"""Finite algebra and orientation checks for the cofinal budget lemma."""

import unittest

from flint import arb, arb_mat, ctx

from audit_finite_schur import positive_ldl
from schur_increment import finite_schur, schur_increment


class SchurIncrementTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512

    def test_exact_correlated_decrement(self):
        matrix = arb_mat([[5, 1, 2, 1], [1, 4, 1, 0], [2, 1, 6, 2], [1, 0, 2, 5]])
        decrement, pivot = schur_increment(matrix, 1, 2, 4)
        difference = finite_schur(matrix, 1, 2) - finite_schur(matrix, 1, 4)
        self.assertTrue(pivot > 0)
        self.assertTrue(decrement[0, 0] > 0)
        self.assertTrue(difference[0, 0].overlaps(decrement[0, 0]))

    def test_finite_positive_is_not_infinite_lower_bound(self):
        matrix = arb_mat([[1, 0, 2], [0, 1, 0], [2, 0, 1]])
        self.assertEqual(finite_schur(matrix, 1, 2)[0, 0], 1)
        self.assertEqual(finite_schur(matrix, 1, 3)[0, 0], -3)
        decrement, _ = schur_increment(matrix, 1, 2, 3)
        self.assertEqual(decrement[0, 0], 4)

    def test_matrix_budget_can_preserve_correlations(self):
        residual = arb_mat([[1, 1]])
        decrement = residual.transpose() * residual
        budget = arb_mat([[2, 1], [1, 2]])
        remainder = budget - decrement
        self.assertEqual(remainder, arb_mat([[1, 0], [0, 1]]))

    def test_indefinite_added_tail_rejected(self):
        with self.assertRaises(ValueError):
            schur_increment(arb_mat([[1, 0, 0], [0, 1, 2], [0, 2, 1]]), 1, 2, 3)

    def test_relative_metric_avoids_scalar_trace_failure(self):
        reference = arb_mat([['0.01', 0], [0, 100]])
        decrement = arb_mat([['0.001', 0], [0, 1]])
        trace = decrement[0, 0] + decrement[1, 1]
        self.assertTrue(reference[0, 0] - trace < 0)
        self.assertTrue(positive_ldl(arb('0.2') * reference - decrement) > 0)
        self.assertTrue(positive_ldl(reference - decrement) > 0)


if __name__ == '__main__':
    unittest.main()
