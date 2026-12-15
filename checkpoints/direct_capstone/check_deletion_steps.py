"""Exact controls for deletion on a square substitution and a tournament."""

from fractions import Fraction as F
from itertools import combinations


def square():
    rows = []
    for i in range(4):
        for j in range(4):
            rows.append((15 << (4 * ((i+1) % 4))) | (1 << (4*i + (j+1) % 4)))
    return rows


def induce(rows, keep):
    return [sum(1 << j for j, v in enumerate(keep) if rows[i] >> v & 1) for i in keep]


def change(rows, deleted, t):
    a, z = 1+t, 1+3*t
    n = len(rows)
    b = [z**(-r.bit_count()) for r in rows]
    s = sum(1 << j for j in deleted)
    keep = [i for i in range(n) if not (s >> i & 1)]
    cost = sum(b[i] * z**((rows[i] & s).bit_count()) for i in keep)
    before = a**n * sum(b)
    after = a**len(keep) * sum(z**(-r.bit_count()) for r in induce(rows, keep))
    assert after == cost * a**len(keep)
    if len(deleted) == 1:
        j = deleted[0]
        incoming = sum(b[i] for i, r in enumerate(rows) if r >> j & 1)
        assert cost == sum(b) - b[j] + 3*t*incoming
    return before, after


def check_square():
    rows = square()
    n = len(rows)
    assert all(r.bit_count() == 5 for r in rows)
    best = {}
    for k in range(1, n):
        def loss(T):
            m = sum(1 << j for j in T)
            return max((r & m).bit_count() - k//3
                       for i, r in enumerate(rows) if not (m >> i & 1))
        best[k] = min(map(loss, combinations(range(n), k)))
    print("Best maximum excess over floor(k/3)", best)
    assert next(k for k in best if best[k] <= 0) == 12
    for k in range(3, n, 3):
        change(rows, range(k), F(1, 8))
    for t in (F(1, 8), F(1, 16), F(1, 32)):
        d = rows
        order = []
        left = list(range(n))
        while len(d) > 1:
            old, new, j = min((*change(d, [j], t), j) for j in range(len(d)))
            assert new <= old
            order.append(left.pop(j))
            d = induce(d, [i for i in range(len(d)) if i != j])
        print("Nonincreasing steps", t, order)


def check_triangle_control():
    # The cyclic tournament contains 0 -> 40 -> 80 -> 0.
    n = 81
    rows = [sum(1 << ((i+k) % n) for k in range(1, 41)) for i in range(n)]
    a = F(4, 3)
    before, after = change(rows, [0], F(1, 3))
    assert before == n * a**n / 2**40 < 1 < after
    # On any induced m-vertex tournament the mean outdegree is (m-1)/2.
    # Squared AM-GM lower bound for the energy at z = 2.
    assert all(m*m * a**(2*m) > 2**(m-1) for m in range(1, n))
    print("Tournament energy below 1, every proper nonempty subset above 1")


if __name__ == "__main__":
    check_square()
    check_triangle_control()
