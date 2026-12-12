"""Exact checks for the two degree floors and the uniform additive bound.

Standalone. All calculations are integral or rational. This is independent of Lean.
"""
from fractions import Fraction as F
from math import factorial
from random import Random


C = F(157, 80)
A = F(146, 243)


def constants():
    assert 2 * 52 <= C * 53
    assert 2 / F(54) == F(1, 27)
    assert A == F(1, 3) * (1 + F(26, 27) * (1 - F(1, 6)))
    assert (A - 1 / C) / (A + 2 / C) >= F(9, 160)
    assert 2 - F(2, 3) * F(9, 160) == C
    x = F(12, 25)
    assert 1 / (1 - 2 * x) == 25
    assert (1 - C * x) / (1 - C / 2) == F(232, 75)
    lo, hi = F(323, 100), F(57, 50)
    for r, y, n in [(25, lo, 11), (F(232, 75), hi, 7)]:
        assert sum(y**i / factorial(i) for i in range(n)) >= r
    assert lo + 3 / C * hi < 5


def total(w, vertices):
    return sum((w[i] for i in vertices), F(0))


def image(out, vertices):
    return set().union(*(out[i] for i in vertices))


def check_levels(out, q, w, high, low, delta):
    vertices = high | low
    assert vertices and high.isdisjoint(low) and 0 < delta <= 1
    assert all(w[i] > 0 for i in vertices)
    d = {i: total(w, out[i] & vertices) for i in vertices}
    assert all(d[i] >= (1 if i in high else delta) for i in vertices)
    f = {i: max(F(0), 1 - total(w, out[i] & high)) for i in high}
    p = [x if i in high else F(3, 2) * x for i, x in enumerate(w)]
    a, b = total(w, high), total(w, low)
    loss = sum(w[i] * f[i] for i in high)
    assert q + 1 <= 2 * sum(w[i] / d[i] for i in vertices)
    bill = 2 * sum(p[i] / total(p, out[i] & vertices) for i in vertices)
    assert q + 1 <= bill <= 2 * a + 3 * b / delta - F(2, 3) * loss
    assert q <= C * a + 3 * b / delta
    if q < 53:
        return False
    balls = {i: (out[i] | image(out, out[i])) & high for i in high}
    for i in high:
        g = sum(w[j] * f[j] for j in out[i] & high)
        assert A * (1 - f[i]) <= total(w, balls[i]) / 3 + g
    if all(C * total(w, (i for i in high if j in table[i])) <= bound
           for table, bound in ((out, 2), (balls, 3)) for j in high):
        assert 160 * loss >= 9 * a
        return True
    return False


def check(out, q, w, roots):
    all_vertices = set(range(len(w)))
    assert min(total(w, row) for row in out) >= 1
    mass = sum(w)
    assert (q - 10) * mass + sum(x * x for x in w) < mass * mass
    for i in all_vertices:
        seen, shell = set(), {i}
        for t in range(1, q + 1):
            shell = image(out, shell) - seen
            assert i not in shell
            seen |= shell
            if 2 * t <= q + 1:
                assert total(w, seen) > t - 5
    checked = 0
    for i in roots:
        high, low = set(), out[i]
        for _ in range(1, (q + 1) // 2):
            nxt = image(out, low) - high - low
            delta = 1 - total(w, nxt)
            if delta > 0:
                check_levels(out, q, w, high, low, delta)
                checked += 1
            high, low = high | low, nxt
    return checked


def interval(q, r):
    n = q * r + 1
    return [{(i + a) % n for a in range(1, r + 1)} for i in range(n)]


def alternating(q):
    """An inner cycle followed by a singleton, repeated (q+1)/2 times."""
    assert q % 2 == 1
    n = (q + 1) // 2 * (q + 2)
    out = []
    w = []
    for t in range(0, n, q + 2):
        for k in range(q + 1):
            out.append({t + (k + 1) % (q + 1), t + q + 1})
            w.append(F(1, q + 1))
        out.append({(t + q + 2 + k) % n for k in range(q + 1)})
        w.append(F(q, q + 1))
    return out, w


def main():
    constants()
    rng = Random(53401)
    calls = 0
    for q in (3, 4, 23, 52, 53, 54, 71, 112):
        for r in (1, 2, 4):
            out = interval(q, r)
            calls += check(out, q, [F(1, r)] * len(out), [0])
            w = [F(rng.randint(1, 8)) for _ in out]
            floor = min(total(w, row) for row in out)
            w = [x / floor for x in w]
            for _ in range(4):
                high = {i for i in range(len(w)) if rng.randrange(3)}
                low = set(range(len(w))) - high
                check_levels(out, q, w, high, low, F(1, 2))
    for q in (53, 71):
        out = interval(q, 1)
        high = set(range(0, len(out), 2))
        low = set(range(1, len(out), 2))
        w = [F(1, 2) if i in high else F(1) for i in range(len(out))]
        assert check_levels(out, q, w, high, low, F(1, 2))
    out, w = alternating(11)
    calls += check(out, 11, w, [0, 12])
    assert total(w, out[12] | image(out, out[12])) == 2 - F(1, 12)
    assert calls > 0
    # Scaling the claimed floor on C_(q+1) changes the normalization.
    # The resulting weights no longer satisfy the floor.
    q = 12000
    assert (q + 1) * F(1000, 1001) < q - 10
    print(f"PASS: constants, two-level estimates, ball tests, {calls} positive layer deficits")


if __name__ == "__main__":
    main()
