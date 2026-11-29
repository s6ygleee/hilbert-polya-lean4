"""Regression of the global/cell split against unsplit entire actions."""

import unittest

from flint import arb, arb_mat, ctx

from exact_action_gram import (
    active_prime_powers, basis, gamma_action, log_moment_primitives,
    shift_basis, square_potential_moment,
)
from split_action_gram import fixed_polar_data, hankel, plain_moments, split_moments


def unsplit_moments(coefficients, gamma, support, branches):
    dimension, length, height = coefficients.nrows(), coefficients.ncols(), gamma.nrows()
    square = [2 * square_potential_moment(power) for power in range(2 * length - 1)]
    total = coefficients * hankel(square, length, length) * coefficients.transpose()
    low = arb_mat(dimension, dimension)
    breaks, shifts = [arb(0), arb(1)], []
    for number, prime in branches:
        shift = arb(number).log() / (2 * support)
        weight = arb(prime).log() / arb(number).sqrt()
        breaks.extend([shift, 1 - shift])
        shifts.append((shift, weight, shift_basis(coefficients, shift, height),
                       shift_basis(coefficients, -shift, height)))
    breaks.sort(key=lambda point: float(point.mid()))
    for left, right in zip(breaks, breaks[1:]):
        midpoint = (left + right) / 2
        image = arb_mat(gamma)
        for shift, weight, plus, minus in shifts:
            if midpoint < 1 - shift:
                image -= weight * plus
            if midpoint > shift:
                image -= weight * minus
        moments = [2 * (right**(power + 1) - left**(power + 1)) / (power + 1)
                   for power in range(2 * height - 1)]
        mixed = [2 * (upper - lower) for upper, lower in zip(
            log_moment_primitives(right, length + height - 1),
            log_moment_primitives(left, length + height - 1))]
        cross = coefficients * hankel(mixed, length, height) * image
        total += image.transpose() * hankel(moments, height, height) * image + cross + cross.transpose()
        low += coefficients * hankel(moments, length, height) * image
    potential = [2 * value for value in log_moment_primitives(arb(1), 2 * length - 1)]
    low += coefficients * hankel(potential, length, length) * coefficients.transpose()
    return low, total


class SplitActionTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512

    def test_plain_recurrence(self):
        left, right = arb('0.13'), arb('0.81')
        for power, value in enumerate(plain_moments(left, right, 60)):
            self.assertTrue(value.overlaps(2 * (right**(power + 1) - left**(power + 1)) / (power + 1)))

    def test_whole_action_cross_terms(self):
        for radius in ('0.2', '1', '1.05', '1.1'):
            with self.subTest(radius=radius):
                support = arb(radius)
                _, coefficients = basis(4)
                gamma = gamma_action(coefficients, support, 12)
                branches = active_prime_powers(support)
                actual = split_moments(coefficients, gamma, support, branches)
                expected = unsplit_moments(coefficients, gamma, support, branches)
                for actual_matrix, expected_matrix in zip(actual[:2], expected):
                    for row in range(4):
                        for column in range(4):
                            self.assertTrue(actual_matrix[row, column].overlaps(expected_matrix[row, column]))
                            self.assertLess(abs(actual_matrix[row, column] - expected_matrix[row, column]), arb('1e-100'))

    def test_new_branch_at_105(self):
        self.assertEqual(active_prime_powers(arb('1.05')),
                         [(2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2)])

    def test_inactive_branch_rejected(self):
        _, coefficients = basis(2)
        gamma = gamma_action(coefficients, arb(1), 4)
        with self.assertRaises(ValueError):
            split_moments(coefficients, gamma, arb(1), [(9, 3)])

    def test_fixed_polar_projection_under_head_growth(self):
        _, small_basis = basis(3)
        _, large_basis = basis(5)
        small, small_error = fixed_polar_data(small_basis, arb(1), 3)
        large, large_error = fixed_polar_data(large_basis, arb(1), 3)
        for index in range(3):
            self.assertTrue(small[index, 0].overlaps(large[index, 0]))
        self.assertEqual(large[3, 0], 0)
        self.assertEqual(large[4, 0], 0)
        self.assertTrue(small_error.overlaps(large_error))
        with self.assertRaises(ValueError):
            fixed_polar_data(small_basis, arb(1), 4)


if __name__ == '__main__':
    unittest.main()
