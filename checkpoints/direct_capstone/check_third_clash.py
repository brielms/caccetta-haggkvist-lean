"""Exact controls for the two cap bounds. Run on Colab with SymPy."""

import sympy as sp


def check_two_caps():
    rows = [14, 132, 24, 48, 96, 322, 387, 268, 5]
    a = sp.Matrix(9, 9, lambda i, j: (rows[i] >> int(j)) & 1)
    assert all(sp.trace(a**d) == 0 for d in (1, 2, 3))
    k = 3
    v = [i for i in range(9) if i != k]
    x = sp.Matrix([a[k, i] for i in v])
    l = sp.Matrix([a[i, k] for i in v])
    b = sp.eye(8) + 3 * a.extract(v, v)
    one = sp.ones(8, 1)
    # Even a signed price of total one and mass at most 1/3 on L
    # must have peak at least 235/234. The two caps need not coincide.
    w = sp.Matrix([7, 3, 19, 18, 0, 21, 7, 3])
    assert min(w) >= 0 and sum(w) == 78
    assert b * w == 81 * one - 8 * l
    bound = (81 - sp.Rational(8, 3)) / sum(w)
    assert bound == sp.Rational(235, 234) > 1
    p = sp.Matrix([0, 69, 72, 85, 46, 93, 0, 69])
    assert min(p) >= 0 and sum(p) == 434 and 3 * p.dot(l) <= sum(p)
    assert b.T * p == 301 * x + 486 * (one - x)
    separate = sp.Rational(301 + 2 * 486, sum(p))
    assert separate < 3
    print("single cap lower bound", bound, "two-cap score", separate)


def triangle_control():
    # This graph has directed triangles. The center identities alone
    # do not use the cycle ban and cannot imply the desired upper bound.
    n = 27
    a = sp.Matrix(n, n, lambda i, j: int(1 <= int(j - i) % n <= 9))
    assert sp.trace(a**3) > 0 and a * sp.ones(n, 1) == 9 * sp.ones(n, 1)
    p = (sp.eye(n) + 3 * a - sp.ones(n)).inv()
    assert min(p) < 0
    keep = list(range(1, n))
    child = a.extract(keep, keep)
    x = sp.Matrix([a[0, i] for i in keep])
    l = sp.Matrix([a[i, 0] for i in keep])
    assert x.dot(child * l) > 0
    one = sp.ones(n - 1, 1)
    u = p.extract(keep, keep) * one
    v = p.extract(keep, keep).T * one
    r = sum(p[0, i] for i in keep)
    s = sum(p[i, 0] for i in keep)
    t = sum(u)
    assert min(u) > 0 and min(v) > 0 and min(r, s) > 0
    assert t == sum(v) == 3 * u.dot(x) == 3 * v.dot(l)
    b = sp.eye(n - 1) + 3 * child
    assert b * u == (t + 1 + r) * one - 3 * r * l
    assert b.T * v == (t + 1 + s) * one - 3 * s * x
    score = 3 * v.dot(b * u) / t**2
    assert score == 3 + 3 / t > 3
    print("triangle control score", score, "gap", score - 3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_two_caps()
    triangle_control()
