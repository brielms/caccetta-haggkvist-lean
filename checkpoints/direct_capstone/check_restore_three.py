"""Exact controls for RestoreThree. Run with assertions enabled on Colab."""

import numpy as np
import sympy as sp

from check_skew_three import graph, pencil
from check_tangent_three import prime


def matrices(rows):
    A = graph(rows)
    n = len(rows)
    assert prime(A)
    assert all(sp.trace(A**i) == 0 for i in (1, 2, 3))
    assert min(sp.eye(n) + A + A.T + A**2) >= 1
    assert min((sp.eye(n) + A)**(n-1)) > 0
    H, K = pencil(A)
    return H, H - K


def check(H, F, bank):
    for i, row in bank.items():
        z = sp.Matrix(row)
        assert z[i] == 0
        for M in H, F:
            err = M*z
            assert all(err[j] <= 0 for j in range(len(row)) if i != j), (i,row,list(err))
            total = sum(err[j] for j in bank)
            assert total < 0 if M is H else total <= 0


def moving():
    H, F = matrices([48, 1, 290, 295, 228, 64, 130, 14, 99])
    bank = {3: [1, 0, 0, 0, 1, 0, 0, 1, 1],
            5: [0, 0, 0, 1, 1, 0, 1, 0, 1]}
    check(H, F, bank)
    p, q = map(sp.Matrix, bank.values())
    # At H row 3 forces the first coefficient to zero. Then at F
    # row 5 forces the second to zero. No fixed nonzero mixture works.
    assert (H*p)[3] == 2 and (H*q)[3] == 0 and (F*q)[5] == 1
    s = sp.Symbol("s")
    rows = ((1-s)*H + s*F)*(s*p + (2-s)*q)
    assert sp.expand(rows[3]) == 0
    assert sp.factor(rows[5]) == (s-1)*(s+2)
    print("n=9 parameter-dependent restoration", sp.factor(rows[5]))


def ternary():
    H, F = matrices([14, 768, 138, 642, 45, 133, 1041, 322, 1616, 1120, 53])
    n = H.rows
    z = np.arange(3**n, dtype=np.int64)[:, None] // (3**np.arange(n)) % 3 - 1
    for C, D in ((H, F), (H.T, F.T)):
        A = np.array(C.col_join(D)).astype(np.int64)
        hits = z[(z@A.T <= 0).all(axis=1)]
        assert len(hits) == 1 and not hits.any()
    bank = {
        1: [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
        2: [0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1],
        4: [1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1],
        5: [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1],
        8: [0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0],
        9: [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1],
    }
    check(H, F, bank)
    print("n=11 no global ternary price, six ternary child prices suffice")


def prune():
    H, F = matrices([190, 124, 248, 496, 992, 1984, 3968, 5888, 15872, 31744,
                     63488, 61441, 57346, 49159, 32783, 31])
    # Nonnegative integer multipliers proving that sum(H*z) >= 0
    # whenever z[0] = 0 and H*z, F*z are nonpositive off 0.
    a = sp.Matrix([0, 576, 576, 378, 432, 0, 0, 384, 387, 360, 576, 192, 576, 0, 396, 288])
    b = sp.zeros(16, 1)
    b[6], b[13] = 1152, 765
    dual = H.T*(64*sp.ones(16, 1) + a) + F.T*b
    assert all(dual[i] == 0 for i in range(1, 16))
    # After dropping index 0 the remaining deletions are stable.
    prices = [
        [1,0,1,1,1,1,1,0,1,1,1,1,0,1,1,1],
        [1,1,0,1,1,1,1,0,1,1,1,1,1,0,1,1],
        [1,1,0,0,1,1,1,0,1,0,1,1,0,1,0,1],
        [1,1,0,1,0,1,1,0,1,1,0,1,0,1,1,0],
        [1,3,0,1,1,0,3,1,1,1,1,1,3,0,1,1],
        [1,0,0,1,1,1,0,0,1,1,1,1,0,0,1,1],
        [1,1,0,1,1,1,1,0,1,1,1,1,1,0,1,1],
        [1,1,0,0,1,1,1,0,0,1,1,1,0,1,0,1],
        [1,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0],
        [0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1],
        [1,0,0,1,1,1,0,0,1,1,1,0,0,1,1,1],
        [1,1,0,1,1,1,1,0,1,1,1,1,0,1,1,1],
        [1,1,0,0,1,1,1,0,0,1,1,1,0,0,1,1],
        [1,1,0,1,0,1,1,0,1,0,1,1,1,0,0,1],
        [1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0],
    ]
    check(H, F, dict(enumerate(prices, 1)))
    print("n=16 exactly the deletions 1 through 15 survive")


if __name__ == "__main__":
    moving()
    ternary()
    prune()
