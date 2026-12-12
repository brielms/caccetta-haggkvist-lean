"""Exact checks for two-step nonedges. Run on Colab."""

from fractions import Fraction

B = Fraction(171351, 500000)


def stats(rows, w):
    n = len(rows)
    deg = [0] * n
    gap = [0] * n
    reach = [0] * n
    for i, row in enumerate(rows):
        for j in range(n):
            if row >> j & 1:
                reach[i] |= rows[j]
    for i, row in enumerate(rows):
        for j in range(n):
            if row >> j & 1:
                deg[i] += w[j]
            elif i != j and not rows[j] >> i & 1:
                if reach[i] >> j & 1 or reach[j] >> i & 1:
                    gap[i] += w[j]
    return deg, gap


def check(rows, w, free=True):
    out, gap = stats(rows, w)
    price = sum(x * y for x, y in zip(w, gap))
    r = min(d for x, d in zip(w, out) if x)
    score = B * price - (1 - B) * r * r
    poly = 2 * price**3 - r**2 * (r**2 + price) * (r**2 + 2 * price)
    if free:
        assert score >= 0
        if r:
            assert score > 0 and poly > 0 and 2 * price > 5 * r**2
            assert min(g for x, g, d in zip(w, gap, out) if x and d == r) > (1 - B) * r
    return r, price, score


def tight(r):
    n = 3*r+1
    return [sum(1 << ((i+j) % n) for j in range(1, r+1)) for i in range(n)]


def run():
    for r in range(1, 48):
        d, g, s = check(tight(r), [1]*(3*r+1))
        assert d == r and g == (3*r+1)*r
    scaled = Fraction(1001, 1000)
    d, g, s = check(tight(2), [1]*7)
    assert B*g > (1-B)*(scaled*d)**2
    assert g < 7*(scaled*d)
    assert 2*g > 5*(scaled*d)**2
    bank = [130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201, 261632,
            523264, 116817920, 116477952, 116556800, 116721664, 83006464, 116793344,
            116413440, 133439488, 133695488, 511, 34078974, 72876154, 43516028,
            35127518, 67633279, 17301758, 5243134]
    n = len(bank)
    i, j, k = next((i, j, k) for i in range(n) for j in range(n) for k in range(n)
                   if (bank[i] >> j) & (bank[j] >> k) & (bank[k] >> i) & 1)
    assert check(bank, [1] * n, False)[2] > 0
    assert check(bank, [int(x in (i, j, k)) for x in range(n)], False)[2] < 0
    print("Tight intervals, scaled control and bank triangle", (i, j, k))

    # Three independent classes joined cyclically. Every vertex in a
    # fourth independent class sends to all three classes.
    for r in range(3, 21):
        classes = [((1 << r) - 1) << (j * r) for j in range(3)]
        rows = [mask for mask in classes[1:] + classes[:1] for _ in range(r)]
        rows.extend([sum(classes)] * r)
        d, g, score = check(rows, [1] * len(rows), False)
        assert d == r and g == 0 and score < 0
        assert B * len(rows) * (r - 1) > (1 - B) * r**2
    print("The linked-pair count detects the cyclic groups")

    # Fixed maximal asymmetric 3-free controls and positive weights.
    for rows in (
        [992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 29696, 20490,
         432, 2078, 21506, 4110],
        [1542, 524, 56, 112, 224, 448, 523649, 523523, 523779, 28, 461318, 94726,
         8711, 16903, 33287, 266759, 193030, 324102, 14854],
        [2627594, 6164, 58816, 6162, 1220, 4130827, 58272, 4186913, 4162089,
         4128811, 58304, 5140, 1108, 4129577, 4137513, 4145705, 530443, 71691,
         727050, 1054730, 2234378, 268298],
    ):
        n = len(rows)
        for k in range(1, 49):
            check(rows, [1 + ((i*i + k*i + k) % 23) for i in range(n)])
    print("Weighted controls passed")


if __name__ == "__main__":
    run()
