"""Exact integer checks for the two signed matrix tests. Run on Colab."""

import sympy as sp

from check_skew_three import graph, pencil
from check_tangent_three import BEYOND, prime


def images(A, C, B):
    H, K = pencil(A)
    F = H - K
    return C*H + H*B, C*F + F*B


def main():
    A = graph(BEYOND)
    n = A.rows
    assert n == 10 and prime(A)
    assert all(sp.trace(A**j) == 0 for j in range(1, 4))
    assert min(sp.eye(n) + A + A.T + A**2) >= 1
    assert min((sp.eye(n) + A)**(n - 1)) > 0

    # A signed price supported at 1 and 2. The symmetric image
    # is the negative outer product of an indicator with itself.
    C = sp.zeros(n)
    for i in [1, 8]:
        C[i, 1], C[i, 2] = 1, -1
    U, W = images(A, C, sp.zeros(n))
    assert max(U) == 0 and min(U) == -3
    assert max(W) == 0 and min(W) < 0 and W == W.T
    print("Four entries", min(U), min(W))

    # Both multipliers are needed for this specific certificate.
    C = sp.zeros(n)
    C[0, :] = sp.Matrix([[2, 1, 0, -1, 1, 0, 1, 0, 0, 0]])
    C[1, 6] = C[2, 6] = 1
    B = sp.zeros(n)
    B[:, 0] = sp.Matrix([0, 0, 1, 1, 1, 1, 0, 1, 0, -1])
    U, W = images(A, C, B)
    assert max(U) == 0 and min(U) == -4
    assert W == W.T and W[0, 1] < 0 < W[0, 0]
    for L, R in [(C, sp.zeros(n)), (sp.zeros(n), B)]:
        u, w = images(A, L, R)
        assert max(u) > 0 or w != w.T
    print("Symmetric image", min(U), min(W), max(W))


if __name__ == "__main__":
    main()
