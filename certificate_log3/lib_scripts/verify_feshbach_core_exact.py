"""Exact rational checks for the finite Feshbach core identities."""

from fractions import Fraction as Q


def matvec(matrix, vector):
    return [sum(matrix[i][j] * vector[j] for j in range(len(vector))) for i in range(len(matrix))]


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def solve_diagonal(diagonal, vector):
    return [value / diagonal[i] for i, value in enumerate(vector)]


def main():
    mu = Q(0)
    diagonal = [Q(1, 10**6), Q(2), Q(3)]
    b = [Q(1, 10**9), Q(1, 1000), Q(1, 1000)]
    y = [-value for value in solve_diagonal(diagonal, b)]
    complement_equation = [diagonal[i] * y[i] + b[i] for i in range(3)]
    k_squared = dot(y, y)
    scalar_residual = -dot(b, solve_diagonal(diagonal, b))
    eta_squared = dot(b, b)
    gap = min(abs(value - mu) for value in diagonal)
    crude_squared = eta_squared / (gap * gap)
    print("complement_equation", complement_equation)
    print("K_squared", k_squared)
    print("scalar_residual", scalar_residual)
    print("eta_squared", eta_squared)
    print("crude_K_bound_squared", crude_squared)
    assert complement_equation == [Q(0), Q(0), Q(0)]
    assert k_squared > 0
    assert scalar_residual < 0
    assert crude_squared > k_squared
    print("FESHBACH CORE EXACT CHECK: PASS")


if __name__ == "__main__":
    main()

