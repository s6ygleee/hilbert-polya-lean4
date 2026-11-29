"""Finite exact counterparts of the entire-complement comparison."""

import unittest

import mpmath as mp
from flint import arb, arb_mat, ctx

from audit_finite_schur import identity, positive_ldl
from certify_remaining_budget import relative_bound, remaining_envelopes, woodbury_remaining
from schur_increment import finite_schur


class RemainingBudgetTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512
        mp.mp.dps = 120

    def test_whole_tail_and_cross_terms(self):
        finite = arb_mat([[5, 1, 1], [1, 4, 1], [1, 1, 4]])
        outer = arb_mat([[1, 1, -1]])
        gram = outer.transpose() * outer
        reference, lower, losses = remaining_envelopes(finite, gram, arb(3), arb(0), 1, 2)
        actual = arb_mat([[5, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, -1], [1, 1, -1, 5]])
        infinite = finite_schur(actual, 1, 4)
        final = finite_schur(finite, 1, 3)
        self.assertTrue(infinite[0, 0] >= lower[0, 0])
        self.assertTrue(losses['model_remaining_after_outer'][0, 0] >= (final - infinite)[0, 0])
        self.assertTrue(losses['model_total_after_start'][0, 0] >= (reference - infinite)[0, 0])
        woodbury = woodbury_remaining(finite, gram, arb(3), 1)
        self.assertTrue(woodbury[0, 0].overlaps(losses['model_remaining_after_outer'][0, 0]))
        broken = arb_mat(gram)
        broken[0, 1] = broken[1, 0] = 0
        _, incorrect, _ = remaining_envelopes(finite, broken, arb(3), arb(0), 1, 2)
        self.assertFalse(incorrect[0, 0].overlaps(lower[0, 0]))

    def test_two_sided_model_error_transfer(self):
        finite = arb_mat([[5, 1, 1], [1, 4, 1], [1, 1, 4]])
        outer = arb_mat([[1, 1, -1]])
        error = arb('0.01')
        _, lower, losses = remaining_envelopes(finite, outer.transpose() * outer, arb(3), error, 1, 2)
        actual = arb_mat([[5, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, -1], [1, 1, -1, 5]])
        actual += error * identity(4)
        infinite = finite_schur(actual, 1, 4)
        last = finite_schur(actual, 1, 3)
        self.assertTrue((last - infinite)[0, 0] <= losses['actual_remaining_after_outer'][0, 0])
        self.assertTrue(infinite[0, 0] >= lower[0, 0])

    def test_relative_certificate_and_replay(self):
        metric = arb_mat([[2, 0], [0, 3]])
        loss = arb_mat([['0.2', '0.1'], ['0.1', '0.3']])
        proposal, _ = relative_bound(metric, loss, identity(2))
        replay, pivot = relative_bound(metric, loss, identity(2), proposal)
        self.assertEqual(proposal, replay)
        self.assertTrue(pivot > 0)
        self.assertTrue(positive_ldl(arb(proposal) * metric - loss) > 0)
        with self.assertRaises(ValueError):
            relative_bound(metric, loss, identity(2), '0.001')

    def test_tail_comparison_must_be_positive(self):
        with self.assertRaises(ValueError):
            remaining_envelopes(identity(3), arb_mat([[0, 0, 0], [0, 5, 0], [0, 0, 5]]), arb(1), arb(0), 1, 2)


if __name__ == '__main__':
    unittest.main()
