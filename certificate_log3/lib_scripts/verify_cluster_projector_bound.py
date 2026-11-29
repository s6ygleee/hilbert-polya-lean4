"""Numerical sanity check for the finite cluster projector bound."""

import numpy as np


def projector(vectors):
    return vectors @ vectors.T


def main():
    a0 = np.diag([0.0, 1.0, 10.0, 11.0])
    perturbation = np.zeros((4, 4))
    perturbation[0, 2] = perturbation[2, 0] = 0.1
    perturbation[1, 3] = perturbation[3, 1] = 0.1
    a = a0 + perturbation
    values, vectors = np.linalg.eigh(a)
    p0 = projector(np.eye(4)[:, :2])
    pa = projector(vectors[:, :2])
    projector_error = np.linalg.norm(pa - p0, 2)
    epsilon = np.linalg.norm(perturbation, 2)
    gamma = 9.0
    bound = 2 * epsilon / gamma
    print("eigenvalues", values)
    print("projector_error", projector_error)
    print("epsilon_over_gamma", epsilon / gamma)
    print("bound", bound)
    assert projector_error <= bound
    print("CLUSTER PROJECTOR BOUND: PASS")


if __name__ == "__main__":
    main()

