"""Exact checks of the adaptive path prices. Run on Colab."""

from fractions import Fraction as F


BETA = F(171351, 500000)
C = 1 - BETA
K = 1 + 1/(C*(1+C))
A = F(3, 8)
ETA = F(21, 40)
Z = F(1, 16)
Q = ETA*A - Z*C*C/2
L = F(36716, 10000)


def polynomial(W):
    M = W - 1 - C - C*C + Q
    p = BETA - Z*(C+M)
    coeff = 1 + C*C - p + 2*Z*(C*C - Q + ETA*A*A/2 + BETA*M)
    return 2*W - p*W**2 - 2*Z*M*(W+F(13, 5)) - coeff*F(5, 2)


def scalar_checks():
    assert K*C*(1+C) == 1 + C*(1+C)
    assert C**3 + Q*BETA > ETA*C
    assert C > ETA*K*F(5, 2)*(1-C)/(1+C)
    assert C*(1+C)*F(5, 2) + BETA*L**2 < 2*L
    # The residual is cubic. Recover its coefficients at W = L.
    x = [polynomial(L+i) for i in (0, 1, 2, 3)]
    d = (x[3] - 3*x[2] + 3*x[1] - x[0])/6
    b = (x[2] - 2*x[1] + x[0])/2 - 3*d
    a = x[1] - x[0] - b - d
    assert min(x[0], a, b, d) > 0
    print("Positive coefficients", x[0], a, b, d)


def check(rows, scale, primal, dual):
    n = len(rows)
    V = range(n)
    w = [F(x, scale) for x in primal]
    h = [F(x, scale) for x in dual]
    O = [{j for j in V if x >> j & 1} for x in rows]
    I = [{k for k in V if i in O[k]} for i in V]
    E = [{j for j in V if j != i and j not in O[i] | I[i]
          and (O[i] & I[j] or O[j] & I[i])} for i in V]
    for i in V:
        assert not (i in O[i] or O[i] & I[i] or any(O[k] & I[i] for k in O[i]))

    def mass(x, neighborhood):
        return sum((x[k] for k in neighborhood), F(0))

    t = [mass(w, o)-1 for o in O]
    theta = [x + y/2 for x, y in zip(t, w)]
    g = [mass(w, e) for e in E]
    G = sum(h)
    assert min(t) >= 0 and min(g) > 0 and all(x*y == 0 for x, y in zip(t, h))
    assert g == [mass(h, p) for p in I]
    assert G == sum(x*y for x, y in zip(w, g))
    m = [min(C, x) for x in theta]
    u = [x/C for x in m]
    z = min(Z, 1/(K*(1+G)))
    v = [w[i]*(C + (z*m[i] if mass(w, I[i]) >= C*g[i] else 0)) for i in V]

    moment = 0
    tests = 0
    for i in V:
        children = list(O[i])
        for bits in range(1 << len(children)):
            T = {j for a, j in enumerate(children) if bits >> a & 1}
            b = mass(w, {k for k in E[i] if I[k] & T})
            assert sum(w[j]*theta[j] for j in T) <= K*mass(w, T)*(b+t[i]-C*mass(w, T))
            assert mass(v, T) <= b+t[i]
            tests += 1
        cost = BETA*g[i] + mass(h, E[i]) - max(C, theta[i])
        assert cost >= 0
        assert sum(h[k]*(g[k]-max(C, theta[i])) for k in I[i]) <= K*g[i]*cost
        moment += w[i]*u[i]*sum(h[k]*(g[k]-theta[i]) for k in I[i])

    assert moment >= A*sum(w[i]*u[i]*g[i] for i in V) - A*A*G/2
    assert 2*sum(w[i]*mass(v, O[i]) for i in V) <= G + sum(
        v[i]*mass(v, E[i]) + 2*w[i]*t[i] for i in V)
    assert G > F(5, 2)
    print(n, "vertices,", tests, "successor subsets, cost", G)


if __name__ == "__main__":
    scalar_checks()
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
