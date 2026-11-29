import unittest

from flint import arb, arb_mat, ctx

from audit_finite_schur import positive_ldl
from certify_coupled_resolvent import coupled_envelopes, perturbation_budget


class CoupledResolventTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512

    def test_full_coupled_inverse_between_envelopes(self):
        tail = arb_mat([[5, 1], [1, 4]])
        coupling = arb_mat([[1, '0.5'], ['-0.5', 1]])
        outer_tail = arb_mat([['0.5', 1], [1, '-0.5']])
        outer_head = arb_mat([[1, -1], ['0.5', 1]])
        lower, upper, direct, corrected = coupled_envelopes(
            tail, coupling, outer_head.transpose() * outer_head,
            outer_tail.transpose() * outer_head, outer_tail.transpose() * outer_tail, arb(2))
        positive_ldl(corrected)
        full = arb_mat([[5, 1, '0.5', 1], [1, 4, 1, '-0.5'],
                        ['0.5', 1, 4, '0.5'], [1, '-0.5', '0.5', 3]])
        entire_coupling = arb_mat([[1, '0.5'], ['-0.5', 1], [1, -1], ['0.5', 1]])
        actual = entire_coupling.transpose() * full.inv() * entire_coupling
        positive_ldl(actual - lower)
        positive_ldl(upper - actual)
        for row in range(2):
            for column in range(2):
                self.assertTrue(abs(upper[row, column] - direct[row, column]) < arb('1e-100'))

    def test_model_error_transfer(self):
        error = arb('0.001')
        tail = arb_mat([[3, 0], [0, 4]])
        actual_tail = arb_mat([['3.0005', 0], [0, '4.0005']])
        coupling = arb_mat([[1], [2]])
        actual_coupling = arb_mat([['1.0003'], ['1.99975']])
        model = (coupling.transpose() * tail.inv() * coupling)[0, 0]
        actual = (actual_coupling.transpose() * actual_tail.inv() * actual_coupling)[0, 0]
        budget = perturbation_budget(error, arb(5).sqrt().upper(), arb(3))
        self.assertTrue(abs(actual - model) < budget)

    def test_positive_shift_data_do_not_bound_zero_shift(self):
        eigenvalue = arb('1e-100')
        coupling_squared = arb('1e-8')
        for shift in (12, 16):
            self.assertTrue(coupling_squared / (eigenvalue + shift) < arb('1e-8'))
        self.assertTrue(coupling_squared / eigenvalue > arb('1e90'))
        negative_eigenvalue = -arb(1) / 2
        self.assertTrue(negative_eigenvalue + 12 > 0)
        self.assertTrue(negative_eigenvalue < 0)

    def test_neumann_condition_and_invalid_budgets(self):
        shifted_inverse = arb(1) / 3
        zero_inverse = shifted_inverse / (1 - shifted_inverse)
        self.assertTrue(zero_inverse.contains(arb(1) / 2))
        with self.assertRaises(ValueError):
            perturbation_budget(arb(1), arb(1), arb(0))
        with self.assertRaises(ValueError):
            coupled_envelopes(arb_mat([[1]]), arb_mat([[0]]), arb_mat([[0]]),
                              arb_mat([[0]]), arb_mat([[0]]), arb(0))


if __name__ == '__main__':
    unittest.main()
