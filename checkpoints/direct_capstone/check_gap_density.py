"""Exact checks of the two path estimates at stationary weights."""

from fractions import Fraction

A = Fraction(171351, 500000)
C = 1 - A


def check(rows, unit, weights, multiplier):
    n = len(rows)
    vertices = range(n)
    w = [Fraction(x, unit) for x in weights]
    h = [Fraction(x, unit) for x in multiplier]
    O = [{j for j in vertices if r >> j & 1} for r in rows]
    I = [{j for j in vertices if i in O[j]} for i in vertices]
    Z = [set(vertices) - {i} - O[i] - I[i] for i in vertices]

    def mass(z, group):
        return sum(z[i] for i in group)

    d = [mass(w, o) for o in O]
    g = [mass(w, z) for z in Z]
    H = [mass(h, z) for z in Z]
    assert min(w) > 0 and min(h) >= 0 and min(d) >= 1 and min(g) > 0
    W = sum(w)
    G = sum(a * b for a, b in zip(w, g))
    D = sum(a * b for a, b in zip(w, d))
    R = sum(a * b for a, b in zip(h, H))
    assert G == sum(h)
    cost = tested = 0
    for j in vertices:
        assert j not in O[j] and not O[j] & I[j]
        assert not any(O[k] & I[j] for k in O[j])
        assert mass(h, I[j]) == g[j]
        assert h[j] == 0 or d[j] == 1
        eps = A * g[j] + H[j] + 1 - d[j] - w[j]
        cost += w[j] * eps
        parents = sorted(I[j])
        for bits in range(1 << len(parents)):
            T = {i for k, i in enumerate(parents) if bits >> k & 1}
            targets = {i for i in Z[j] if O[i] & T}
            assert mass(h, T) <= mass(w, targets) + eps
            tested += 1

    assert 2 * G <= G + R + 2 * cost
    assert 2 * (D - W + sum(x*x for x in w)) + sum(x*x for x in h) <= (2*A-1)*G + G*G
    assert 2 * W <= (1 + C*C) * G + 2 * A * D
    cap = G * (2 - 3*A + 3*A*A + A*G) / (2*C)
    assert 1 <= A * W <= A * cap
    assert 1 < (A*cap-1)**2 + A*C*(1+C)*G
    assert 1000000 * G > 2384699
    print(n, "vertices,", tested, "subsets, ordered cost", G)


if __name__ == "__main__":
    check([6, 8, 10, 16, 1], 4, [4, 3, 1, 4, 4], [4, 4, 0, 4, 4])
    check([18, 4, 88, 17, 32, 66, 9], 9,
          [6, 6, 9, 3, 3, 9, 3], [2, 15, 2, 5, 18, 7, 13])
    check([898, 2068, 4680, 17, 4800, 2122, 1281, 4132, 3202, 1312, 2186, 28, 608], 32,
          [16, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8],
          [7, 15, 15, 26, 7, 7, 38, 34, 15, 11, 11, 15, 11])
    check([33248, 57373, 57457, 57429, 57569, 2944, 2464, 6912, 7680, 70666, 65566, 71170,
           66574, 16864, 481, 8672, 57375], 52,
          [4, 3, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 12, 4, 4, 4, 13],
          [4, 16, 12, 12, 12, 12, 12, 12, 16, 12, 12, 12, 12, 4, 4, 4, 0])
    for r in range(1, 10):
        n = 3*r + 1
        check([sum(1 << ((i+j) % n) for j in range(1, r+1)) for i in range(n)],
              r, [1]*n, [1]*n)

    cutoff = Fraction(2384699, 1000000)
    U = cutoff * (2 - 3*A + 3*A*A + A*cutoff) / (2*C)
    assert (A*U-1)**2 + A*C*(1+C)*cutoff < 1
