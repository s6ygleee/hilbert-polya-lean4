"""Independent small-case formula tests, not full analytic proof substitutes."""

import sys
import unittest
from pathlib import Path

import mpmath as mp
from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact_action_gram import active_prime_powers, basis, certify_endpoint, gamma_action, log_moment_primitive, log_moment_primitives, rho_coefficients, square_potential_moment


class ActionTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 384
        mp.mp.dps = 65

    def close(self, value, expected):
        self.assertLess(abs(mp.mpf(value.mid().str(75, radius=False)) - expected), mp.mpf('1e-55'))

    def test_exact_basis_and_endpoint(self):
        integers, _ = basis(12)
        self.assertEqual(certify_endpoint(integers), 144)

    def test_prime_power_births(self):
        self.assertEqual(active_prime_powers(arb(1)), [(2, 2), (3, 3), (4, 2), (5, 5), (7, 7)])
        self.assertEqual(active_prime_powers(arb('1.1')),
                         [(2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2), (9, 3)])
        with self.assertRaises(ValueError):
            active_prime_powers(arb(7).log() / 2)

    def test_log_moments(self):
        for power in (0, 1, 8):
            for endpoint in ('0.3', '1'):
                upper = mp.mpf(endpoint)
                expected = mp.quad(lambda point: point**power * (-mp.log(4 * point * (1 - point)) / 2), [0, upper])
                self.close(log_moment_primitive(arb(endpoint), power), expected)

    def test_batched_log_moments(self):
        for text in ('0', '0.1', '0.5', '0.99', '1'):
            point = arb(text)
            values = log_moment_primitives(point, 40)
            self.assertEqual(len(values), 40)
            for power, value in enumerate(values):
                self.assertTrue(value.overlaps(log_moment_primitive(point, power)))

    def test_square_moments(self):
        for power in (0, 1, 8):
            expected = mp.quad(lambda point: point**power * (-mp.log(4 * point * (1 - point)) / 2)**2, [0, mp.mpf('0.5'), 1])
            self.close(square_potential_moment(power), expected)

    def test_gamma_action(self):
        _, coefficients = basis(3)
        support = arb(7).log() / 2
        action = gamma_action(coefficients, support, 6)
        rationals = rho_coefficients(6)
        support_mp = mp.log(7) / 2
        point = mp.mpf('0.3')
        for column in range(3):
            value = sum((action[power, column] * arb('0.3')**power for power in range(action.nrows())), arb(0))
            def integrand(other):
                argument = 2 * support_mp * abs(point - other)
                kernel = sum(mp.mpf(coefficient.numerator) / coefficient.denominator * argument**degree
                             for degree, coefficient in enumerate(rationals))
                return -2 * support_mp * kernel * mp.sqrt(mp.mpf(4 * column + 3) / 2) * mp.legendre(2 * column + 1, 2 * other - 1)
            self.close(value, mp.quad(integrand, [0, point, 1]))


if __name__ == '__main__':
    unittest.main()
