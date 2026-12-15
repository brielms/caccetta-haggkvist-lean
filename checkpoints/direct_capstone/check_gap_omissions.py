"""Exact arithmetic checks for adaptive omissions. Run on Colab with NumPy."""

from fractions import Fraction

import numpy as np


def matrices(rows):
    n = len(rows)
    a = np.array([[bits >> j & 1 for j in range(n)] for bits in rows], dtype=int)
    assert not np.diag(a).any()
    e = 1 - np.eye(n, dtype=int) - np.maximum(a, a.T)
    return a, e


def drift_counterexample():
    rows = [252, 189, 504, 1776, 3808, 7872, 32256, 15936, 32256, 113664,
            129024, 258048, 516096, 1032192, 1015810, 983043, 917511, 786447, 524319, 63]
    p = [10, 0, 21, 0, 0, 0, 2, 0, 22, 0, 0, 0, 0, 0, 1, 16, 0, 0, 0, 0]
    alpha = [176403092061744, 172887026997216, 177801175433598, 174765200705466,
             174858879421626, 175024555796706, 175690481970311, 175289988402726,
             29633529238933, 150877105922628, 176023290243066, 176232971832666,
             176461987234506, 176701559140806, 151790636610048, 168014591830620,
             196017023802390, 174203128408506, 173864821171146, 173431960160586]
    a, _ = matrices(rows)
    for k in (1, 7):
        inner = np.array([[int(1 <= (j-i) % k <= (k-1)//3) for j in range(k)]
                          for i in range(k)])
        g = np.kron(a, np.ones((k, k), dtype=int)) + np.kron(np.eye(20, dtype=int), inner)
        n, r = 20*k, 6*k + (k-1)//3
        assert not (np.diag(g).any() or (g*g.T).any() or ((g @ g)*g.T).any())
        assert (g.sum(axis=1) == r).all()
        reach = np.eye(n, dtype=bool) | (g != 0)
        for i in range(n):
            reach |= reach[:, i, None] & reach[None, i, :]
        assert reach.all()
        e = 1 - np.eye(n, dtype=int) - g - g.T
        # Python integers for every large product.
        b = np.repeat(np.array(alpha, dtype=object), k)
        q = np.repeat(np.array(p, dtype=object), k)
        assert min(b) > 0 and (g.T @ b == r * b).all()
        assert min(q) >= 0 and sum(q) > 0
        drift = r - Fraction(sum(e @ b), sum(b))
        margin = Fraction(n * min((e-g.T) @ q), sum(q))
        assert margin == k * Fraction(35, 18)
        assert drift == -k * Fraction(2572703820326525, 3325973006385294)
        score = margin + 2*drift
        assert score > (2 if k == 7 else 0)
        print(n, r, score)


def no_fixed_set(m):
    """Branch over retained sets. A row with a zero upper bound forces
    every undecided positive entry in and every negative entry out.
    """
    def bits(vec):
        return sum(1 << int(i) for i in np.flatnonzero(vec))

    rows = [(bits(row > 0), bits(row < 0)) for row in m]
    rows.sort(key=lambda z: z[0].bit_count() - z[1].bit_count())
    visits = 0

    def visit(yes, no):
        nonlocal visits
        visits += 1
        while True:
            old = yes | no
            for positive, negative in rows:
                upper = (positive & ~no).bit_count() - (negative & yes).bit_count()
                if upper < 0:
                    return
                if upper == 0:
                    yes |= positive & ~no
                    no |= negative & ~yes
            if old == yes | no:
                break
        for i in range(len(m)):
            if not (yes | no) & (1 << i):
                visit(yes | (1 << i), no)
                visit(yes, no | (1 << i))
                return
        assert yes == 0, yes

    visit(0, 0)
    return visits


def two_sets():
    rows = [4342250, 296884, 8861792, 8949472, 2714208, 703680, 9556864,
            72063232, 84012544, 74266624, 3135488, 37478400, 53176320,
            91701248, 8159400, 27209728, 115228672, 116916248, 132255872,
            132390916, 99353604, 130056205, 8428622, 83916962, 37833739,
            9463309, 54547478]
    a, e = matrices(rows)
    assert not (a*a.T).any() and (a.sum(axis=1) == 9).all()
    assert (np.linalg.matrix_power(a + np.eye(27, dtype=object), 27) > 0).all()
    assert ((a @ a)*a.T).any()  # The example contains triangles.
    s, t = np.zeros(27, dtype=int), np.zeros(27, dtype=int)
    s[[5, 9, 10, 12, 13, 14, 22]] = 1
    t[22] = 1
    m = a - e
    assert min(m @ s) < 0 and min(m @ t) < 0 and min(m @ (s+t)) == 0
    print("No fixed nonempty set. Search nodes", no_fixed_set(m))


if __name__ == "__main__":
    two_sets()
    drift_counterexample()
