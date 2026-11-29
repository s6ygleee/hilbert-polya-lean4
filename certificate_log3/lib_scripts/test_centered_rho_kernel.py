"""All-finite-radius analytic model, not an all-radius positivity test."""

import unittest

from flint import arb, ctx

from centered_rho_kernel import (
    cauchy_data, centered_coefficients, choose_order, evaluate_centered,
    monomial_coefficients, operator_error,
)
from exact_action_gram import ball, basis, gamma_action, gamma_action_from_coefficients, polar_data, rho_coefficients


class CenteredKernelTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 1024

    def test_every_finite_radius_has_error_budget(self):
        for radius in ('0.1', '1', '2', '10', '1000000'):
            support = arb(radius)
            order = choose_order(support, arb('1e-30'))
            self.assertTrue(operator_error(support, order) < arb('1e-30'))
            circle, _, ratio = cauchy_data(support)
            self.assertTrue(circle > support)
            self.assertTrue(circle < (support**2 + arb.pi()**2).sqrt())
            self.assertTrue(0 < ratio < 1)

    def test_formal_series_encloses_rho(self):
        for radius in ('1', '2', '3'):
            support = arb(radius)
            order = choose_order(support, arb('1e-25'))
            coefficients = centered_coefficients(support, order)
            error = operator_error(support, order) / (2 * support)
            for argument in (arb(0), support / 2, support, 2 * support):
                exact = arb(1) / 4 if argument == 0 else (-argument / 2).exp() / (1 - (-2 * argument).exp()) - 1 / (2 * argument)
                actual = evaluate_centered(argument, support, coefficients)
                self.assertTrue((actual + arb(0, error)).contains(exact))

    def test_polynomial_translation_is_identity(self):
        support = arb(2)
        centered = centered_coefficients(support, 40)
        plain = monomial_coefficients(support, centered)
        for argument in (arb(0), arb(1), arb(2), arb(4)):
            value = arb(0)
            for coefficient in reversed(plain):
                value = value * argument + coefficient
            self.assertTrue(value.overlaps(evaluate_centered(argument, support, centered)))

    def test_original_gamma_api_unchanged(self):
        _, coefficients = basis(3)
        support = arb(1)
        old = gamma_action(coefficients, support, 10)
        new = gamma_action_from_coefficients(coefficients, support, [ball(value) for value in rho_coefficients(10)])
        for row in range(old.nrows()):
            for column in range(old.ncols()):
                self.assertTrue(old[row, column].overlaps(new[row, column]))
                self.assertTrue(abs(old[row, column] - new[row, column]) < arb('1e-250'))

    def test_large_radius_polar_error_stays_valid(self):
        _, coefficients = basis(1)
        support = arb(500)
        vector, error = polar_data(coefficients, support)
        parameter = support / 2
        exact = (arb(3) / 2).sqrt() * 2 * (parameter * parameter.cosh() - parameter.sinh()) / parameter**2
        self.assertTrue(error.is_finite() and error > 0)
        self.assertTrue(2 * support * abs(exact**2 - vector[0, 0]**2) < error)

    def test_cap_restored_and_invalid_radius_rejected(self):
        before = ctx.cap
        centered_coefficients(arb(2), 40)
        self.assertEqual(ctx.cap, before)
        with self.assertRaises(ValueError):
            cauchy_data(arb(0))


if __name__ == '__main__':
    unittest.main()
