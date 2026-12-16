"""Rational checks for StationaryFlux.md. Run on Colab with assertions enabled."""
from fractions import Fraction as F

from check_level_limits import data


def profile(rows, w, p):
    """Complete joins between slots. Regular cyclic interval fillers inside."""
    n = len(w)
    vertices = range(n)
    out = [{j for j in vertices if v >> j & 1} for v in rows]
    second = [set().union(*(out[j] for j in row)) - row for row in out]
    for i in vertices:
        assert i not in out[i] | second[i]
        assert not any(i in out[j] for j in second[i])
    deg = [sum(w[j] for j in row) for row in out]
    r = max(deg)
    d = [r - v for v in deg]
    s = [d[i] + sum(w[j] for j in second[i]) for i in vertices]
    assert all(3 * d[i] < w[i] for i in vertices)
    incoming = [[d[i] if i == j else w[i] * (j in out[i])
                 for i in vertices] for j in vertices]
    assert min(p) > 0
    assert all(sum(a * x for a, x in zip(row, p)) == r * p[j]
               for j, row in enumerate(incoming))
    f = [sum(incoming[i]) + s[i] - 2 * r for i in vertices]
    return out, d, r, s, incoming, f


def peak():
    w = [8, 1, 9, 2, 7, 3, 2, 3, 2]
    p = [24465, 29982, 25078, 23244, 27219, 22347, 27642, 22347, 27642]
    rows = [6, 12, 24, 336, 480, 67, 129, 259, 33]
    out, _, r, _, incoming, f = profile(rows, w, p)
    for i in range(9):
        seen = {i}
        for _ in range(8):
            seen = seen.union(*(out[j] for j in seen))
        assert len(seen) == 9
    assert sum(w) == 37 and r == 11 and p.index(max(p)) == 1 and p.count(max(p)) == 1
    pred = [i for i, c in enumerate(incoming[1]) if c]
    levels = sorted({p[i] for i in pred}, reverse=True)
    scores = [sum(incoming[1][i] * f[i] for i in pred if p[i] >= b) for b in levels]
    assert scores == [-8, -2] and incoming[2][1] * f[1] == 3
    print("Maximum head fails", scores, "successor head pays", 3)


def peeling():
    w = [126, 127, 115, 108, 126, 137, 92]
    p = [F(1), F(2388196078, 2377387123), F(23186603054, 21396484107),
         F(20517747028, 21396484107), F(21320419346, 21396484107),
         F(2498618510, 2377387123), F(58254236974, 54679903829)]
    rows = [(1 << ((i + 1) % 7)) | (1 << ((i + 2) % 7)) for i in range(7)]
    out, d, r, s, incoming, f = profile(rows, w, p)
    assert (sum(w), r) == (831, 263)
    b = sorted(p, reverse=True)[2]
    H = {i for i in range(7) if p[i] > b}
    assert H == {2, 6} and sum(w[i] * f[i] for i in H) == -230
    y = {j: sum(incoming[j][i] * (p[i] / b - 1) for i in H) for j in H}
    load = {i: d[i] * y[i] + sum(w[j] * y[j] for j in out[i] & H) for i in H}
    B = max(load.values())
    X = sum(w[i] * y[i] ** 2 for i in H)
    Y = sum(w[i] * y[i] for i in H)
    charge = sum(w[i] * (r - s[i]) * load[i] for i in H)
    assert 0 < B <= Y
    assert r * X - (Y**2 - X) / 2 < charge
    assert 4 * charge < 4 * r * X - 2 * Y**2 + (Y - B)**2
    assert sum(w[i] * f[i] * load[i] for i in H) > 0
    print("Peeling pays", 4 * r * X - 2 * Y**2 + (Y - B)**2 - 4 * charge)


def scores(z, t, scale):
    """At each prefix return its score and its score weighted by internal outdegrees."""
    _, g, f, _, _ = data(z, t)
    assert len(set(g)) == 4
    order = sorted(range(4), key=lambda i: -g[i])
    result = []
    for k in range(1, 5):
        S = order[:k]
        def degree(i):
            j = (i + 1) % 4
            return t * sum(z[l] for l in S) + (z[j] if j in S else 0) + max(z) - z[j]
        result.append((sum(f[i] for i in S) * scale**2,
                       sum(f[i] * degree(i) for i in S) * scale**3))
    return result


def networks(original):
    a, b = [8, 7, 6, 7], [8, 10, 8, 11]
    t, groups, den, K = (298, 30, 1900, 10**8) if original else (598, 35, 3800, 10**9)
    R, ga, A, na, da = data(a, t)
    r, gb, _, nb, db = data(b, 1)
    m = R // r
    assert r * m == R and ga[1] == gb[0] == 1
    X, Y = scores(a, t, 1), scores(b, 1, m)
    u, v = Y[0]
    prefixes = [(u, v)]
    counts = []
    last = F(1)
    for j in range(1, groups + 1):
        h = F(den - j, den)
        assert h < last and den * h == den - j
        last = h * min(ga)
        assert last > max(gb[1:])
        if original:
            c = (-9 * u) // (10 * sum(x for x in A if x > 0))
        else:
            c = min((-9 * u) // (10 * max(x for x, _ in X)),
                    (-9 * v) // (10 * max(y for _, y in X)))
        assert c > 0
        counts.append(c)
        prefixes.extend((u + c * x, v + c * y) for x, y in X)
        u, v = prefixes[-1]
    prefixes.extend((u + x - Y[0][0], v + y - Y[0][1]) for x, y in Y[1:])
    edits = sum(c * (2 * den - j) for j, c in enumerate(counts, 1))
    assert K > den and K > sum(c * (den - j) for j, c in enumerate(counts, 1))
    error = edits * (2 + K * (R + max(da, m * db)))
    weighted_error = K * R * (error + 2 * edits)
    N = K * (m * nb + sum(counts) * na)
    assert N > 3 * K * R
    assert max(u for u, _ in prefixes) * K**2 + error < 0
    if original:
        assert (sum(counts), len(prefixes)) == (3168, 124)
        u, v = prefixes[2]
        assert (u, v) == (-98892, 1858562928)
        lower = v * K**3 - weighted_error
        assert lower > 0 and K * max(da, m * db) + edits < 3 * K * R
        assert 3 * lower + u * K**2 - error > 0
        print("Original network, weighted lower bound", lower)
    else:
        assert (sum(counts), len(prefixes)) == (6411, 144)
        worst = max(v for _, v in prefixes) * K**3 + weighted_error
        assert worst < 0
        # One non-receiving head in a first-group A slot of type 1.
        local = 3 * (7 * t + 2) * K**2 - error
        assert A[1] == 3 * 7 * (3 * t + 1) and local > 0
        print("Second network", N, "degree", R * K, "upper bound", worst, "local lower", local)


if __name__ == "__main__":
    assert __debug__
    peak()
    peeling()
    networks(True)
    networks(False)
