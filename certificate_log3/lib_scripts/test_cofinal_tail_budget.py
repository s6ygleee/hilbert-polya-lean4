"""Exact finite regression cases for the global theorem's algebra, not RH tests."""

import sys
import unittest
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpq_mat

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cofinal_tail_budget import cutoff_certificate, residual_lower_expression, tail_debit


class CofinalTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 384

    def test_explicit_cutoffs(self):
        for radius in ('0.01', '1', '2', '10', '100', '1000'):
            record = cutoff_certificate(radius)
            self.assertTrue(record['tail_greater_than_one'])
            self.assertFalse(record['head_generated'])
            self.assertIsNone(record['full_form_positive'])
            exponent = int(record['cutoff_exponent'])
            self.assertTrue(exponent * arb(2).log() - tail_debit(radius) > 1)

    def test_elementary_kernel_range(self):
        for text in ('0.0001', '0.1', '1', '2', '10', '100'):
            argument = arb(text)
            kernel = (-argument / 2).exp() / (1 - (-2 * argument).exp()) - 1 / (2 * argument)
            self.assertTrue(kernel > -arb(1) / 4)
            self.assertTrue(kernel < arb(3) / 4)

    def test_exact_residual_identity(self):
        complement = fmpq_mat([[2, 1], [1, 3]])
        coupling = fmpq_mat([[1, 2], [-1, 1]])
        candidate = fmpq_mat([['1/3', '1/5'], ['-1/4', '2/7']])
        residual = coupling - complement * candidate
        cross = coupling.transpose() * candidate
        energy = candidate.transpose() * complement * candidate
        exact = coupling.transpose() * complement.inv() * coupling
        self.assertEqual(exact, cross + cross.transpose() - energy
                         + residual.transpose() * complement.inv() * residual)

    def test_exact_candidate_removes_conservative_loss(self):
        head = arb_mat([[1]])
        coupling = arb_mat([[1], [0]])
        complement = arb_mat([[100, 0], [0, 1]])
        exact_candidate = arb_mat([['0.01'], [0]])
        residual = coupling - complement * exact_candidate
        cross = coupling.transpose() * exact_candidate
        energy = exact_candidate.transpose() * complement * exact_candidate
        lower = residual_lower_expression(head, cross, energy, residual.transpose() * residual, 1)
        self.assertTrue(lower[0, 0] > arb('0.98'))
        self.assertEqual((head - coupling.transpose() * coupling)[0, 0], arb(0))

    def test_semidefinite_head_is_not_excluded(self):
        zero = arb_mat([[0]])
        self.assertEqual(residual_lower_expression(zero, zero, zero, zero, 1), zero)

    def test_reject_invalid_inputs(self):
        with self.assertRaises(ValueError):
            cutoff_certificate(0)
        zero = arb_mat([[0]])
        with self.assertRaises(ValueError):
            residual_lower_expression(zero, zero, zero, zero, 0)
        with self.assertRaises(ValueError):
            residual_lower_expression(zero, arb_mat(2, 2), zero, zero, 1)


if __name__ == '__main__':
    unittest.main()
