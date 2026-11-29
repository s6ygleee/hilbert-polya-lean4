"""Legacy check; use audit_finite_schur.py to revalidate gamma and the basis."""

from pathlib import Path
import re
import sys
import mpmath as mp
from flint import arb, arb_mat, ctx

TOKEN = re.compile(r"\[([^\]]+)\]")


def midpoint_decimal(value):
    text = str(value).strip()
    if text.startswith("["):
        text = text[1:]
    return text.split(" +/- ", 1)[0]


def read_matrix(path):
    rows = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        tokens = TOKEN.findall(line)
        if tokens:
            rows.append([arb("[" + token + "]") for token in tokens])
    if not rows or any(len(row) != len(rows) for row in rows):
        raise ValueError("matrix is not square")
    return rows


def main():
    if len(sys.argv) != 5:
        raise SystemExit("usage: certify_weighted_schur_head.py MATRIX N R OUTPUT")
    ctx.prec = 512
    matrix_path = Path(sys.argv[1])
    n, r = int(sys.argv[2]), int(sys.argv[3])
    output = Path(sys.argv[4])
    rows = read_matrix(matrix_path)
    if len(rows) != n or not (0 < r < n):
        raise ValueError("dimension/cutoff mismatch")

    gamma = arb("2.2738884036566342479412968639360681916108231519927")
    c_matrix = arb_mat(n - r, r)
    b_matrix = arb_mat(r, r)
    for i in range(n - r):
        for j in range(r):
            c_matrix[i, j] = rows[r + i][j]
    for i in range(r):
        for j in range(r):
            b_matrix[i, j] = rows[i][j]
    gram_matrix = c_matrix.transpose() * c_matrix
    schur_matrix = b_matrix - gram_matrix / gamma
    mp.mp.dps = 140
    midpoint = mp.matrix(
        [[mp.mpf(midpoint_decimal(schur_matrix[i, j])) for j in range(r)] for i in range(r)]
    )
    midpoint = (midpoint + midpoint.T) / 2
    _, vectors = mp.eigsy(midpoint)

    vector_matrix = arb_mat(r, r)
    for i in range(r):
        for j in range(r):
            vector_matrix[i, j] = arb(str(vectors[i, j]))
    transformed_matrix = vector_matrix.transpose() * schur_matrix * vector_matrix

    margins = []
    for i in range(r):
        radius = arb(0)
        for j in range(r):
            if i != j:
                radius += abs(transformed_matrix[i, j]).upper()
        margins.append(transformed_matrix[i, i].lower() - radius)
    lower = min(margins)
    lines = [
        f"matrix={matrix_path}",
        f"N={n}",
        f"r={r}",
        f"gamma_lower={gamma}",
        f"preconditioned_schur_lower={lower}",
        f"PASS_weighted_schur={lower > 0}",
    ]
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
