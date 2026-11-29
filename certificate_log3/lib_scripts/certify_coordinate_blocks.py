"""Legacy block diagnostics; a failed sufficient bound is inconclusive.

Use audit_finite_schur.py for the current finite positivity certificate.
"""

from pathlib import Path
import re
import sys
from flint import arb, arb_mat, ctx


TOKEN = re.compile(r"\[([^\]]+)\]")


def read_matrix(path):
    rows = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        tokens = TOKEN.findall(line)
        if tokens:
            rows.append([arb("[" + token + "]") for token in tokens])
    if not rows or any(len(row) != len(rows) for row in rows):
        raise ValueError("matrix is not square or contains no interval rows")
    return rows


def main():
    if len(sys.argv) != 5:
        raise SystemExit("usage: certify_coordinate_blocks.py MATRIX N R OUTPUT")
    ctx.prec = 1024
    matrix_path = Path(sys.argv[1])
    n = int(sys.argv[2])
    r = int(sys.argv[3])
    output = Path(sys.argv[4])
    rows = read_matrix(matrix_path)
    if len(rows) != n or r <= 0 or r >= n:
        raise ValueError("dimension/cutoff mismatch")

    # Frobenius norm is a rigorous, inexpensive upper bound for ||C||_2.
    gram_upper = arb(0)
    for i in range(r, n):
        for j in range(r):
            bound = abs(rows[i][j]).upper()
            gram_upper += bound * bound
    epsilon_upper = gram_upper.sqrt().upper()

    # A sharper interval bound comes from the Hermitian Gram enclosure C*C.
    c_matrix = arb_mat(n - r, r)
    for i in range(n - r):
        for j in range(r):
            c_matrix[i, j] = rows[r + i][j]
    gram_matrix = c_matrix.transpose() * c_matrix
    gram_eigenvalues = gram_matrix.eig(algorithm="rump", multiple=True, nonstop=True)
    gram_upper_eigen = max(value.real.upper() for value in gram_eigenvalues)
    epsilon_gram_upper = gram_upper_eigen.sqrt().upper()

    # Gershgorin lower bound for the Hermitian complement D.  If positive,
    # this certifies dist((-infinity,0], spec(D)) from below.
    gersh_lower = None
    gersh_rows = []
    for i in range(r, n):
        diagonal_lower = rows[i][i].lower()
        radius = arb(0)
        for j in range(r, n):
            if i != j:
                radius += abs(rows[i][j]).upper()
        row_lower = diagonal_lower - radius
        gersh_rows.append(row_lower)
        gersh_lower = row_lower if gersh_lower is None else min(gersh_lower, row_lower)

    d_dim = n - r
    d_matrix = arb_mat(d_dim, d_dim)
    for i in range(d_dim):
        for j in range(d_dim):
            d_matrix[i, j] = rows[r + i][r + j]
    eigenvalues = d_matrix.eig(algorithm="rump", multiple=True)
    eigen_lower = min(value.real.lower() for value in eigenvalues)

    # Weighted Schur enclosure B - gamma^{-1} C*C, using the certified lower
    # endpoint of the complement spectrum.
    b_matrix = arb_mat(r, r)
    for i in range(r):
        for j in range(r):
            b_matrix[i, j] = rows[i][j]
    schur_matrix = b_matrix - gram_matrix * (arb(1) / eigen_lower)
    schur_eigenvalues = schur_matrix.eig(
        algorithm="rump", multiple=True, nonstop=True
    )
    schur_lower = min(value.real.lower() for value in schur_eigenvalues)

    lines = [
        f"matrix={matrix_path}",
        f"N={n}",
        f"r={r}",
        f"epsilon_frobenius_upper={epsilon_upper}",
        f"epsilon_gram_upper={epsilon_gram_upper}",
        f"gamma_gershgorin_lower_for_(-inf,0]={gersh_lower}",
        f"gamma_eigen_lower_for_(-inf,0]={eigen_lower}",
        f"weighted_schur_lower={schur_lower}",
        f"two_epsilon_minus_gamma={2 * epsilon_upper - gersh_lower}",
        f"two_gram_epsilon_minus_gamma={2 * epsilon_gram_upper - eigen_lower}",
        f"PASS_D_positive={gersh_lower > 0}",
        f"PASS_D_eigen_positive={eigen_lower > 0}",
        f"PASS_small_coupling={gersh_lower > 2 * epsilon_upper}",
        f"PASS_gram_small_coupling={eigen_lower > 2 * epsilon_gram_upper}",
        f"PASS_weighted_schur={schur_lower > 0}",
    ]
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
