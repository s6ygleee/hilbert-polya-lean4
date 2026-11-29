"""Independent acceptance and rejection cases for the certificate gates."""

import tempfile
import unittest
import sys
from pathlib import Path

import mpmath as mp
from flint import arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import congruence_certificate, load_symmetric, positive_ldl


class CertificateTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 512
        mp.mp.dps = 140

    def test_positive_rational_matrix(self):
        matrix = arb_mat([[2, 1], [1, 2]])
        self.assertTrue(positive_ldl(matrix) > 0)
        margin, error, eigen_lower = congruence_certificate(matrix)
        self.assertTrue(margin > 0)
        self.assertTrue(error < 1)
        self.assertTrue(eigen_lower > 0)
        self.assertTrue(eigen_lower < 1.001)

    def test_indefinite_matrix_rejected(self):
        matrix = arb_mat([[1, 2], [2, 1]])
        with self.assertRaises(ValueError):
            positive_ldl(matrix)
        with self.assertRaises(ValueError):
            congruence_certificate(matrix)

    def test_semidefinite_pivot_rejected(self):
        with self.assertRaises(ValueError):
            positive_ldl(arb_mat([[1, 1], [1, 1]]))

    def test_incompatible_transposes_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "matrix.txt"
            source.write_text("[2] [1]\n[0] [2]\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                load_symmetric(source)

    def test_nested_matrix_format(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "matrix.txt"
            source.write_text("APP2\n[[2 +/- 0.001], [1]]\n[[1], [2]]\n", encoding="utf-8")
            matrix = load_symmetric(source)
            self.assertEqual(matrix.nrows(), 2)
            self.assertTrue(positive_ldl(matrix) > 0)


if __name__ == "__main__":
    unittest.main()
