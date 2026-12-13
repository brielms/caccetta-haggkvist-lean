"""Exact controls for TangentThree. Run with assertions enabled on Colab."""

import sympy as sp

from check_skew_three import graph, mixed_column, pencil

# The s = 1 witness from check_skew_pencil.py.
ENDPOINT = [
    545542402, 143032580, 503480328, 905990145, 572993580, 604816716,
    420529027, 448927763, 17072132, 843059353, 420794822, 851964217,
    2097154, 539252067, 1048578, 301990408, 908916073, 33652744,
    557060, 1041289932, 448959126, 671400294, 581316915, 426036,
    446091932, 536883201, 838881473, 302155784, 37752833, 17666,
]
INTERIOR = [
    1542, 524, 56, 112, 224, 448, 4193665, 4193539, 4193795, 28, 461318,
    3928582, 532999, 16903, 33287, 3150343, 3863046, 3731974, 3930630,
    1073671, 2105863, 12807,
]
BEYOND = [6, 640, 898, 71, 329, 585, 1, 624, 98, 80]
s = sp.Symbol("s")


def prime(A):
    # Every module containing i and j must also contain every splitter.
    for i in range(A.rows):
        for j in range(i):
            block = {i, j}
            todo = [j]
            while todo:
                a = todo.pop()
                for b in set(range(A.rows)) - block:
                    if A[i, b] != A[a, b] or A[b, i] != A[b, a]:
                        block.add(b)
                        todo.append(b)
            if len(block) < A.rows:
                return False
    return True


def data(rows):
    A = graph(rows)
    n = A.rows
    assert all(sp.trace(A**j) == 0 for j in range(1, 4))
    assert min(sp.eye(n) + A + A.T + A**2) >= 1
    assert min((sp.eye(n) + A)**(n - 1)) > 0
    H, K = pencil(A)
    M = H - s*K
    d = sp.Poly(M.det(method="domain-ge"), s)
    assert not d.is_zero
    return A, M, d


def signed_column(M, lo, hi):
    # Nonzero same-sign polynomials in column zero of the adjugate.
    signs = set()
    for j in range(M.rows):
        f = sp.Poly((-1)**j * M.minor_submatrix(0, j).det(method="domain-ge"), s)
        assert not f.is_zero and not f.count_roots(lo, hi)
        signs.add(sp.sign(f.eval(lo)))
    assert len(signs) == 1


def main():
    _, _, d = data(ENDPOINT)
    assert d.intervals(inf=0, sup=1) == [((1, 1), 1)]
    print("n=30 only the endpoint s=1")

    _, M, d = data(INTERIOR)
    ((lo, hi), mult), = d.intervals(inf=0, sup=1, eps=sp.Rational(1, 10**8))
    assert mult == 1 and sp.Rational(992, 1000) < lo < hi < sp.Rational(993, 1000)
    assert mixed_column(M, s, lo, hi)
    assert mixed_column(M.T, s, lo, hi)
    print("n=22 both null lines have mixed signs", lo, hi)

    A, M, d = data(BEYOND)
    assert prime(A)
    lo, hi = sp.Rational(1444, 1000), sp.Rational(1445, 1000)
    assert d.eval(lo)*d.eval(hi) < 0 and d.count_roots(lo, hi) == 1
    signed_column(M, lo, hi)
    signed_column(M.T, lo, hi)
    assert not sp.Poly((M + sp.ones(A.rows)).det(method="domain-ge"), s).count_roots(lo, hi)
    # A common normalized vector would kill K and H since 3 - 2s != 0,
    # contradicting the nonzero determinant polynomial.
    print("n=10 prime, distinct positive laws beyond one", lo, hi)


if __name__ == "__main__":
    main()
