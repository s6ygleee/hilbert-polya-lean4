import unittest

import mpmath as mp
from flint import arb, arb_mat, ctx

from audit_finite_schur import identity, positive_ldl
from certify_weighted_tail_bridge import propose_beta, upper_witness, weighted_bridge


class WeightedTailBridgeTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512
        mp.mp.dps = 140

    def test_cross_terms_are_not_discarded(self):
        tail = arb_mat([[3, 0], [0, 4]])
        gram = arb_mat([[2, 1], [1, 2]])
        result = weighted_bridge(tail, identity(2), gram, arb(1) / 2, arb(2))
        self.assertEqual(result[0, 1], arb(-1) / 2)
        positive_ldl(result)

    def test_certified_beta_and_necessary_witness(self):
        matrix = arb_mat([[2, 0], [0, 3]])
        gram = arb_mat([[4, 1], [1, 5]])
        numerator, _, lower, entries = propose_beta(matrix, gram)
        positive_ldl(matrix - gram / (arb(numerator) / 100))
        direction = arb_mat(2, 1, [arb(value) for value in entries])
        ratio = ((direction.transpose() * gram * direction)[0, 0]
                 / (direction.transpose() * matrix * direction)[0, 0])
        self.assertTrue(lower <= ratio.upper())
        self.assertTrue(lower > 2)

    def test_actual_upper_correction_and_scope(self):
        positive = arb_mat([[1, 0], [0, 2]])
        reference = arb_mat([[100, 0], [0, 100]])
        witness = upper_witness(positive - reference / 4, arb('0.01'))
        self.assertTrue(witness['negative_after_correction'])
        positive_ldl(positive)
        small = upper_witness(positive, arb(0), reference)
        self.assertTrue(arb(small['weighted_rayleigh_upper']) < arb('0.011'))

    def test_invalid_bridge_rejected(self):
        for weight, beta in ((0, 1), (1, 1), (arb(1) / 2, 0)):
            with self.assertRaises(ValueError):
                weighted_bridge(identity(1), identity(1), identity(1), arb(weight), arb(beta))


if __name__ == '__main__':
    unittest.main()
