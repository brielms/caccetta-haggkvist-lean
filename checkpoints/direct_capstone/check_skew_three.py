"""Exact tests of the SkewThree pencil. Run on Colab with assertions enabled."""

import sympy as sp

# Includes the transport reversal controls and the prime order-nine examples.
CONTROLS = [
    [274, 20, 104, 33, 68, 257, 168, 10, 146],
    [98, 100, 552, 129, 140, 832, 784, 3, 152, 392],
    [546, 84, 392, 513, 200, 82, 140, 9, 176, 290],
    [898, 2068, 4680, 17, 4800, 2122, 1281, 4132, 3202, 1312, 2186, 28, 608],
    [2627594, 6164, 58816, 6162, 1220, 4130827, 58272, 4186913, 4162089, 4128811, 58304, 5140, 1108, 4129577, 4137513, 4145705, 530443, 71691, 727050, 1054730, 2234378, 268298],
    [1868768, 10455133, 2066673, 2066645, 2064801, 9984, 527264, 8992, 26112, 29696, 14700554, 852400, 14682142, 14701570, 14684174, 1115104, 132000, 993, 99232, 328608, 590816, 2066527, 4163677, 6260829],
    [1542, 524, 56, 112, 224, 448, 523649, 523523, 523779, 28, 461318, 94726, 8711, 16903, 33287, 266759, 193030, 324102, 14854],
    [992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 29696, 20490, 432, 2078, 21506, 4110],
    [992, 805, 82185, 2241, 81926, 115328, 10416, 39440, 83008, 115968, 8264, 45058, 9218, 54, 7176, 70932, 21512],
    [112, 4369, 4115, 3073, 224, 2816, 1792, 3080, 4744, 4236, 38, 70, 153],
    [14, 3076, 3592, 896, 7, 1041, 2065, 272, 114, 480, 200, 168],
    [14, 1796, 264, 640, 41, 133, 1041, 322, 592, 1120, 52],
    [30, 14352, 40978, 16404, 41984, 8259, 1289, 105, 33285, 163, 54016, 16584, 51592, 7232, 804, 2720],
    [10, 1540, 264, 640, 41, 133, 1041, 322, 593, 1120, 52],
    [106510, 70148, 46592, 102406, 69643, 31, 2465, 65593, 178, 19648, 2512, 440, 57920, 20224, 3424, 26368, 61444],
    [14, 9220, 12672, 11012, 18497, 8195, 553, 18240, 21040, 4130, 16472, 16546, 3088, 4240, 609],
    [2058, 1540, 264, 2688, 2089, 133, 1041, 322, 593, 1120, 52, 642],
    [14, 5124, 61576, 60288, 67, 2053, 41, 10000, 9234, 2096, 608, 4370, 58560, 17936, 34320, 1936],
    [10336, 16321, 16259, 6, 12, 24, 48, 4193, 8416, 353, 736, 1376, 2656, 5216],
    [14, 132, 24, 48, 96, 322, 387, 268, 5],
    [18, 4, 88, 17, 32, 66, 9],
    [26, 28, 264, 48, 96, 192, 132, 263, 25],
    [2, 4, 8, 16, 32, 5],
    [62, 4, 8, 112, 34, 66, 130, 23],
]


def graph(rows):
    n = len(rows)
    return sp.Matrix(n, n, lambda i, j: (rows[i] >> int(j)) & 1)


def pencil(A):
    n = A.rows
    return sp.eye(n) + 3 * A - sp.ones(n), A - A.T


def mixed_column(M, s, lo, hi):
    # A nonzero cofactor implies corank one. Two opposite signs
    # in one adjugate column exclude any positive-mass nonnegative kernel.
    for a in range(M.rows):
        signs = set()
        for b in range(M.rows):
            f = sp.Poly((-1)**(a+b) * M.minor_submatrix(a, b).det(method="domain-ge"), s)
            if f.is_zero or f.count_roots(lo, hi):
                continue
            signs.add(sp.sign(f.eval(lo)))
            if 1 in signs and -1 in signs:
                return True
    return False


def check(A):
    n = A.rows
    assert all(sp.trace(A**j) == 0 for j in range(1, 4))
    H, K = pencil(A)
    s = sp.Symbol("s")
    M = H - s * K
    d = sp.Poly(M.det(method="domain-ge"), s)
    assert not d.is_zero
    roots = d.intervals(inf=0, sup=1, eps=sp.Rational(1, 10**8))
    for (lo, hi), mult in roots:
        assert 0 < lo < hi < 1 and mult == 1
        assert mixed_column(M, s, lo, hi) or mixed_column(M.T, s, lo, hi)
    return len(roots)


def check_endpoint(A):
    n = A.rows
    assert all(sp.trace(A**j) == 0 for j in range(1, 4))
    assert min(sp.eye(n) + A + A.T + A**2) >= 1
    H, K = pencil(A)
    s = sp.Symbol("s")
    M = H - s * K
    d = sp.Poly(M.det(method="domain-ge"), s)
    assert not d.is_zero
    roots = d.intervals(inf=0, sup=1, eps=sp.Rational(1, 10**8))
    print("roots", n, roots)
    for (lo, hi), mult in roots:
        if lo == hi == 1:
            continue
        assert 0 < lo < hi < 1 and mult == 1
        assert mixed_column(M, s, lo, hi) or mixed_column(M.T, s, lo, hi)
    F = H - K
    u, = F.nullspace()
    v, = F.T.nullspace()
    u, v = u / sum(u), v / sum(v)
    score = (v.T * K * u)[0]
    print("endpoint", n, "support", sum(z != 0 for z in u), sum(z != 0 for z in v), "score", score)
    assert min(u) == min(v) == 0 and score < 0


ENDPOINTS = [
    [1313802, 3092, 29376, 3090, 580, 2067467, 2093473, 2081065, 2064427, 29120, 2580, 532, 2064809, 2068777, 2072873, 265227, 35851, 363530, 527370, 1117194, 134154],
    [6, 12, 152, 176, 96, 65, 3, 112],
    [6, 396, 392, 368, 33, 1, 49, 376, 112],
]


def monotonicity():
    A = graph(CONTROLS[13])
    H, K = pencil(A)
    values = []
    for t in (0, sp.Rational(1, 10)):
        P = (H - t * K).inv()
        x, y = P * sp.ones(A.rows, 1), P.T * sp.ones(A.rows, 1)
        assert max(x) < 0 and max(y) < 0
        values.append(1 / sum(x))
    assert values[1] < values[0] < 0
    print("decreasing values", *values)


if __name__ == "__main__":
    monotonicity()
    for rows in ENDPOINTS:
        check_endpoint(graph(rows))
    graphs = list(map(graph, CONTROLS))
    graphs.append(sp.Matrix(20, 20, lambda i, j: int((j - i) % 20 in (3, 5, 7, 9, 16, 18))))
    counts = [check(A) for A in graphs]
    print(len(counts), "pencils", sum(counts), "roots excluded by sign", counts)
