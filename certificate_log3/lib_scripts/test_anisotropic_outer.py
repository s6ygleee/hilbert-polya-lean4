import unittest
from unittest.mock import patch

import mpmath as mp
from flint import arb, arb_mat, ctx

from audit_anisotropic_outer import quotient_record, residual_gram, separator_matrix
from audit_finite_schur import positive_ldl


class AnisotropicOuterTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512
        mp.mp.dps = 140

    def test_block_separator_can_fail_for_positive_full_matrix(self):
        full = arb_mat([[1, '0.8', '0.64'], ['0.8', 1, '0.8'], ['0.64', '0.8', 1]])
        positive_ldl(full)
        separator = separator_matrix(arb_mat([[1]]), arb_mat([[1]]),
                                     arb_mat([['0.8']]), arb_mat([['0.8']]), arb(1))
        self.assertTrue(separator[0, 0] < arb('-0.27'))
        self.assertTrue(separator[0, 0].contains(arb('-0.28')))

    def test_residual_keeps_mixed_terms(self):
        inner_action = arb_mat([[1, 2], [3, 1]])
        outer_action = arb_mat([[2], [1]])
        candidate = arb_mat([['0.5', '-0.5']])
        inner = inner_action.transpose() * inner_action
        cross = inner_action.transpose() * outer_action
        outer = outer_action.transpose() * outer_action
        actual = residual_gram(inner, cross, outer, candidate)
        difference = inner_action - outer_action * candidate
        direct = difference.transpose() * difference
        self.assertEqual(actual, direct)
        self.assertNotEqual(actual, inner + candidate.transpose() * outer * candidate)

    def test_quotient_replay_uses_no_numerical_solver(self):
        matrix = arb_mat([[2, 0], [0, 3]])
        gram = arb_mat([[3, 1], [1, 4]])
        saved, lower = quotient_record(matrix, gram)
        with patch.object(mp, 'eigsy', side_effect=AssertionError('eigensolver called')):
            with patch.object(mp, 'cholesky', side_effect=AssertionError('Cholesky called')):
                replay, replay_lower = quotient_record(matrix, gram, saved)
        self.assertEqual(saved['entries'], replay['entries'])
        self.assertTrue(lower.overlaps(replay_lower))

    def test_separator_rejects_nonpositive_boundary(self):
        with self.assertRaises(ValueError):
            separator_matrix(arb_mat([[1]]), arb_mat([[1]]), arb_mat([[0]]),
                             arb_mat([[0]]), arb(0))

    def test_masked_obstruction_survives_model_error_without_refuting_positivity(self):
        full = arb_mat([[1, '0.8', '0.64'], ['0.8', 1, '0.8'], ['0.64', '0.8', 1]])
        positive_ldl(full)
        masked = arb_mat(full)
        masked[0, 2] = masked[2, 0] = 0
        direction = arb_mat([['-0.8'], [1], ['-0.8']])
        value = (direction.transpose() * masked * direction)[0, 0]
        norm = (direction.transpose() * direction)[0, 0]
        self.assertTrue(value + 4 * arb('0.01') * norm < 0)


if __name__ == '__main__':
    unittest.main()
