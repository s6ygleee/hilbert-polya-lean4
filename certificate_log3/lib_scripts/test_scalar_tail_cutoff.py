import unittest

from flint import arb, ctx

from exact_action_gram import ball, harmonic
from plan_scalar_tail_cutoff import cutoff_bracket, harmonic_beta_bounds


class ScalarCutoffTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 256

    def test_bounds_against_exact_harmonic_numbers(self):
        for dimension in (1, 3, 12, 100, 501):
            threshold = arb(10)
            lower, upper = harmonic_beta_bounds(dimension, threshold)
            exact = ball(harmonic(2 * dimension + 1)) - arb.const_euler() - threshold
            self.assertTrue(lower < exact < upper)

    def test_bracket_scopes(self):
        for threshold in (arb(-3), arb(2), arb(8), arb(15)):
            lower, upper = cutoff_bracket(threshold, 12)
            self.assertGreaterEqual(upper, 12)
            self.assertTrue(harmonic_beta_bounds(upper, threshold)[0] > 0)
            if lower is not None:
                self.assertTrue(harmonic_beta_bounds(lower, threshold)[1] < 0)
                self.assertLess(lower, upper)
        with self.assertRaises(ValueError):
            cutoff_bracket(arb(1), 0)


if __name__ == '__main__':
    unittest.main()
