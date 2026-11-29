"""Regression tests for exact series and certified hybrid error bounds."""

import sys
import unittest
from fractions import Fraction
from math import factorial
from pathlib import Path

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from global_rho_enclosure import choose_orders, enclosure, error_bounds, rational_coefficients


class GlobalKernelTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512

    def test_exact_series_recurrence(self):
        coefficients = rational_coefficients(30)
        self.assertEqual(coefficients[0], Fraction(1, 4))
        for degree in range(1, 32):
            product = sum((Fraction(2**index, factorial(index)) * coefficients[degree - index]
                           for index in range(1, degree + 1)), Fraction(0))
            expected = (Fraction(3, 2)**degree / factorial(degree)
                        - Fraction(2**degree, factorial(degree + 1)))
            self.assertEqual(product, expected)

    def test_point_enclosures(self):
        self.assertTrue(enclosure(arb(0)).contains(arb(1) / 4))
        for text in ('0.0001', '0.3', '1', '1.01', '2', '10', '100'):
            argument = arb(text)
            direct = (-argument / 2).exp() / (1 - (-2 * argument).exp()) - 1 / (2 * argument)
            self.assertTrue(enclosure(argument).overlaps(direct), text)

    def test_split_crossing(self):
        interval = arb('0.9').union(arb('1.1'))
        result = enclosure(interval)
        for text in ('0.9', '0.99', '1', '1.01', '1.1'):
            self.assertTrue(result.contains(enclosure(arb(text))), text)

    def test_positive_geometric_remainder(self):
        terms = 12
        _, far_error = error_bounds(30, terms)
        for text in ('1', '2', '10'):
            argument = arb(text)
            full = (-argument / 2).exp() / (1 - (-2 * argument).exp())
            partial = sum(((-(2 * index + arb(1) / 2) * argument).exp()
                           for index in range(terms)), arb(0))
            exact_tail = (-(2 * terms + arb(1) / 2) * argument).exp() / (1 - (-2 * argument).exp())
            self.assertTrue((full - partial).overlaps(exact_tail))
            self.assertTrue(exact_tail > 0)
            self.assertTrue(exact_tail <= far_error)

    def test_arbitrary_finite_radius_error_budget(self):
        for radius in ('0.01', '1', '10', '1000000', '1e100'):
            order, terms, bound = choose_orders(radius, '1e-50')
            self.assertGreaterEqual(order, 0)
            self.assertGreater(terms, 0)
            self.assertTrue(bound < arb('1e-50'))

    def test_reject_invalid_domains(self):
        for call in (lambda: enclosure(-1), lambda: error_bounds(-1, 1),
                     lambda: error_bounds(1, 0), lambda: error_bounds(1, 1, arb(3)),
                     lambda: choose_orders(0, '1e-5')):
            with self.assertRaises(ValueError):
                call()


if __name__ == '__main__':
    unittest.main()
