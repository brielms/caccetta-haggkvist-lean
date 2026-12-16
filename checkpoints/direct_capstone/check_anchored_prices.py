"""Fixed certificates for the incidence calculations in StationaryFlux.md.
All operations on the 18-slot quotient are exact. Run on Colab without -O.
"""
from sympy import Matrix, diag, eye, ones

MASKS = (126, 228, 232, 496, 482, 960, 1920, 3840, 7680, 15360, 30720,
         28673, 24583, 16415, 63)
W = (2787880, 739540, 1048240, 945340, 636640, 2270440, 2700820, 3004300,
     343000, 2465380, 2557360, 2903140, 1230100, 1757920, 2526700, 27953851,
     27906214, 27922093)
PRICES = (43350, 0, 6581, 1391, 0, 16021, 49646, 16093, 0, 10392,
          39028, 33534, 590, 2782, 30634, 249858, 250051, 250047)
# Point prices per vertex, in units of 10^-8.
NEAR = (167581032, 1990468, 69539306, 16593269, 1990468, 77478639, 198009532,
        58952921, 1990468, 46898594, 164940378, 124749693, 7363018,
        18899753, 131367073, 97262801, 97498587, 97443136)
# Triples give head slot, last included predecessor slot, and multiplier.
RAW = [(0, 14, 1409), (0, 12, 12874), (1, 4, 30289), (3, 2, 28649),
       (5, 2, 85758), (5, 4, 6469), (7, 4, 13821), (8, 8, 1000000),
       (10, 9, 30666), (13, 12, 23162), (15, 2, 2463), (15, 10, 16668),
       (15, 4, 61080), (16, 16, 258075), (16, 15, 98194)]
ANCHORED = [(0, 13, 2055), (1, 4, 565), (4, 4, 373), (5, 4, 589),
            (7, 4, 1306), (8, 8, 5610), (10, 9, 178), (12, 9, 1465),
            (14, 10, 14), (15, 5, 548), (15, 9, 2954), (15, 4, 154),
            (16, 16, 10000), (16, 15, 3435)]


def verify():
    n = len(W)
    V = range(n)
    def edge(i, j):
        i, j = int(i), int(j)
        if i < 15 and j < 15:
            return (MASKS[i] >> j) & 1
        return int((i < 15 and j == 15) or (i == 15 and j == 16) or
                   (i == 16 and j == 17) or (i == 17 and j < 15))

    A = Matrix(n, n, edge)
    I = eye(n)
    J = ones(n, n)
    assert all((A**k).trace() == 0 for k in (1, 2, 3))
    assert min((I + A)**(n - 1)) > 0
    assert all(w > 3 and w % 3 == 1 for w in W)
    T = diag(*[(w - 1) // 3 for w in W])
    N = diag(*W)
    O, P = A * N + T, A.T * N + T
    one = ones(n, 1)
    r = 37224164
    assert O * one == r * one
    p, = (P - r * I).nullspace()
    p = p / p[0]
    order = sorted(V, key=lambda j: -p[j])
    assert min(p) > 0 and len(set(p)) == n
    assert order == [13, 8, 5, 2, 10, 0, 11, 16, 7, 17, 6, 14, 15, 1, 9, 12, 3, 4]
    twice = (A**2).applyfunc(lambda a: 1 if a > 0 else 0)
    B = twice.multiply_elementwise(J - A) * N + T
    assert B == J * N - I - O - P
    for k in (0, 10**9):
        s = 3 * k + 1
        # k=0 denotes the original graph.
        f = s - 1 if k else 1
        out, inc = f * O + k * I, f * P + k * I
        degree = f * r + k
        assert inc * p == degree * p and out * one == degree * one
        rows = {}
        for j in V:
            v = [0] * n
            for t in order:
                if inc[j, t] > 0:
                    v[t] = inc[j, t]
                    rows[j, t] = Matrix([v])
        assert len(rows) == 119
        C = Matrix.vstack(*rows.values())
        u = sum((a * rows[j, t] for j, t, a in RAW), 0 * C[0, :])
        h = sum((a * rows[j, t] for j, t, a in ANCHORED), 0 * C[0, :])
        D = (inc - out) * one
        gap = s * J * N - I - out - inc
        two = s * B + O + k * I if k else B
        for name, G in [('gap', gap - out), ('two', two - out)]:
            old = max(C * G * N.inv() * Matrix(PRICES))
            assert old < 0 and (k or old == -457332)
            assert max(abs(q - 10**8) for q in NEAR) < 98100000
            bad = max(C * G * Matrix(NEAR))
            raw = 100 * sum(u * G) - 97 * sum(abs(q) for q in u * G)
            anchor = sum(h * G) + (h * D)[0] - sum(abs(q) for q in h * G)
            assert bad < 0 < min(raw, anchor)
            print(k, name, 'bad', bad, 'raw', raw, 'anchor', anchor)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
